// png-squeeze-01: a lossless PNG re-encoder that squeezes screenshots into the
// smallest PNG it can, in one 60-second run over a set of 8.
//
// How it works:
//   1. Decode each stored input PNG (colour type 6, unfiltered rows) to RGBA.
//   2. Analyse the image: palette form when it holds at most 256 colours (two
//      palette orders: by count and by luminance), grey / grey+alpha when every
//      pixel is grey, RGB / RGBA otherwise, dropping the alpha channel when every
//      pixel is opaque, and a tRNS transparent key when exactly one transparent
//      value exists. Fully transparent pixels keep their colour exactly.
//   3. Filter selection: one fused pass over each row computes all five PNG
//      filters once and fills one output buffer per strategy (fixed 0/1/2/4,
//      per-row minimum-sum, per-row fewest-distinct-pairs, and per-row brute
//      force weighed by a real level-4 deflate of the row after the previous
//      32 KiB). Every candidate is weighed by a level-6 deflate and the smallest
//      wins.
//   4. Final compression: an optimal-parse DEFLATE in the manner of zopfli
//      (hash-chain lazy matching for frequencies, then a shortest-path parse
//      over 256 KiB blocks with dynamic Huffman codes, rebuilt once from the
//      parse), with a bounded chain (1024 on small inputs, 256 on large ones)
//      and a fixed good-match cutoff, so the work - and the output - is fully
//      deterministic. If it ever loses to zlib level 9 on the same data, the
//      zlib stream is used instead.
// Only Node built-ins are used. No clock, no randomness, no environment reads
// beyond the input/output directories the harness mounts, so two executions
// write byte-identical output.

// Zopfli-lite optimal-parse DEFLATE, my own implementation (standard DEFLATE/RFC1951 techniques).
// API: deflateOptimal(data: Uint8Array, opts) -> Uint8Array (a zlib stream).

// ---- DEFLATE tables ----
const LEN_BASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEN_EXTRA = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DIST_BASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DIST_EXTRA = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
const CL_ORDER = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];

function lenSymbol(len) {
  // binary search over LEN_BASE
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return lo; // symbol 257+lo
}
function distSymbol(d) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= d) lo = mid; else hi = mid - 1; }
  return lo;
}

// ---- Huffman lengths from frequencies (max 15), zlib gen_bitlen style ----
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  // collect symbols with freq > 0
  let count = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) count++;
  if (count === 0) return lens;
  if (count === 1) {
    for (let i = 0; i < n; i++) if (freq[i] > 0) { lens[i] = 1; break; }
    return lens;
  }
  // Build Huffman tree with a simple binary heap of node indices.
  // nodes: leaves 0..n-1 (symbol), internal nodes n.. ; each node: freq, left, right, depth
  const maxNodes = 2 * count;
  const nf = new Float64Array(maxNodes); // freq
  const left = new Int32Array(maxNodes);
  const right = new Int32Array(maxNodes);
  const depth = new Int32Array(maxNodes);
  // heap of node ids, min by (freq, depth)
  const heap = new Int32Array(maxNodes + 2);
  let heapLen = 0;
  const less = (a, b) => nf[a] < nf[b] || (nf[a] === nf[b] && depth[a] <= depth[b]);
  const heapPush = (v) => {
    let i = ++heapLen;
    heap[i] = v;
    while (i > 1) {
      const p = i >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  };
  const heapPop = () => {
    const top = heap[1];
    heap[1] = heap[heapLen--];
    let i = 1;
    for (;;) {
      let c = i << 1;
      if (c > heapLen) break;
      if (c + 1 <= heapLen && less(heap[c + 1], heap[c])) c++;
      if (!less(heap[c], heap[i])) break;
      const t = heap[i]; heap[i] = heap[c]; heap[c] = t;
      i = c;
    }
    return top;
  };
  let nodes = 0;
  for (let i = 0; i < n; i++) {
    if (freq[i] > 0) { nf[nodes] = freq[i]; left[nodes] = -1; right[nodes] = -1; depth[nodes] = 0; heapPush(nodes); nodes++; }
  }
  // leaves are nodes 0..count-1 with symbol = order of appearance; keep sym map
  const symOf = new Int32Array(maxNodes);
  let k = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) symOf[k++] = i;
  while (heapLen >= 2) {
    const a = heapPop(), b = heapPop();
    const id = nodes++;
    nf[id] = nf[a] + nf[b];
    left[id] = a; right[id] = b;
    depth[id] = Math.max(depth[a], depth[b]) + 1;
    heapPush(id);
  }
  const root = heap[1];
  // compute leaf depths via stack
  const blCount = new Int32Array(maxBits + 1);
  const stack = [root];
  const depStack = [0];
  let overflow = 0;
  const leafDepth = new Int32Array(n);
  while (stack.length) {
    const node = stack.pop();
    const d = depStack.pop();
    if (left[node] === -1) {
      const s = symOf[node];
      leafDepth[s] = d;
      if (d > maxBits) { blCount[maxBits]++; overflow++; }
      else blCount[d]++;
    } else {
      stack.push(left[node]); depStack.push(d + 1);
      stack.push(right[node]); depStack.push(d + 1);
    }
  }
  // Repair an oversubscribed length count (Kraft sum > 1) after clamping lengths to
  // maxBits. One step takes a code at length b < maxBits and a code at maxBits and
  // replaces them with two codes at b+1: the code count stays the same and the Kraft
  // sum (in units of 2^-maxBits) drops by exactly 1. The excess E is an integer below
  // the number of clamped codes, so exactly E steps reach a complete code.
  {
    const T = 1 << maxBits;
    let U = 0;
    for (let b = 1; b <= maxBits; b++) U += blCount[b] * (1 << (maxBits - b));
    let guard = 0;
    while (U > T) {
      if (++guard > 100000) throw new Error('length-limit repair did not converge');
      let b = -1;
      for (let k = maxBits - 1; k >= 1; k--) if (blCount[k] > 0) { b = k; break; }
      if (b === -1 || blCount[maxBits] === 0) throw new Error('no code to move in length-limit repair');
      blCount[b]--;
      blCount[b + 1] += 2;
      blCount[maxBits]--;
      U -= 1;
    }
    if (U !== T) throw new Error('length-limit repair left an incomplete code');
  }
  // assign lengths: least frequent symbols get longest lengths
  const order = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
  order.sort((a, b) => freq[a] - freq[b] || a - b);
  let idx = 0;
  for (let bits = maxBits; bits >= 1; bits--) {
    let c = blCount[bits];
    while (c-- > 0) lens[order[idx++]] = bits;
  }
  // Safety net: the lengths must form a complete code (Kraft == 1) within maxBits.
  // If anything above went wrong, fall back to a balanced code (lengths k or k+1
  // by frequency rank), which is always complete.
  {
    let units = 0, bad = idx !== order.length;
    for (let i = 0; i < n; i++) {
      if (lens[i] === 0 || lens[i] > maxBits) { if (freq[i] > 0) bad = true; continue; }
      units += 1 << (maxBits - lens[i]);
    }
    if (bad || units !== (1 << maxBits)) {
      lens.fill(0);
      const m = order.length;
      const k = Math.max(1, Math.floor(Math.log2(m)));
      const short = (1 << (k + 1)) - m; // codes of length k (go to the most frequent)
      for (let j = 0; j < m; j++) lens[order[m - 1 - j]] = j < short ? k : k + 1;
    }
  }
  return lens;
}

// canonical codes from lengths; returns {codes, lens} with codes bit-reversed for LSB-first writing
function canonicalCodes(lens) {
  const n = lens.length;
  const maxBits = Math.max(0, ...lens);
  const blCount = new Int32Array(maxBits + 1);
  for (let i = 0; i < n; i++) blCount[lens[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(maxBits + 1);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lens[i];
    if (len === 0) continue;
    const c = nextCode[len]++;
    // reverse bits of c (len bits)
    let r = 0;
    for (let b = 0; b < len; b++) r = (r << 1) | ((c >> b) & 1);
    codes[i] = r;
  }
  return codes;
}

// ---- bit writer over a preallocated buffer ----
class BitW {
  constructor(cap) {
    this.buf = new Uint8Array(cap);
    this.pos = 0;
    this.acc = 0;
    this.nbits = 0;
  }
  grow() {
    const nb = new Uint8Array(this.buf.length * 2);
    nb.set(this.buf.subarray(0, this.pos));
    this.buf = nb;
  }
  write(code, len) {
    this.acc |= code << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.acc & 255;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.acc & 255;
      this.acc = 0; this.nbits = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- LZ77 matcher (hash chains) ----
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
function hash3(d, i) {
  const x = (d[i] << 16) | (d[i + 1] << 8) | d[i + 2];
  return ((x * 2654435761) >>> 17) & HASH_MASK;
}

class Matcher {
  constructor(n) {
    this.head = new Int32Array(HASH_SIZE).fill(-1);
    this.prev = new Int32Array(n);
  }
  reset() { this.head.fill(-1); }
  insert(d, pos) {
    const h = hash3(d, pos);
    this.prev[pos] = this.head[h];
    this.head[h] = pos;
  }
  // longest match at pos within [pos, end); returns [len, dist]; maxChain limits work.
  // Stops early once a match of goodLen is found: a longer one saves little.
  longest(d, pos, end, maxChain, goodLen = 258) {
    const maxLen = Math.min(258, end - pos);
    if (maxLen < 3) return [0, 0];
    let bestLen = 0, bestDist = 0;
    let cur = this.head[hash3(d, pos)];
    let chain = maxChain;
    while (cur >= 0 && chain-- > 0) {
      const dist = pos - cur;
      if (dist > 32768) break;
      // quick check: the byte just past the current best must match to beat it
      if (bestLen > 0 && d[cur + bestLen] !== d[pos + bestLen]) { cur = this.prev[cur]; continue; }
      let len = 0;
      while (len + 4 <= maxLen) {
        if (d[cur + len] !== d[pos + len] || d[cur + len + 1] !== d[pos + len + 1] ||
            d[cur + len + 2] !== d[pos + len + 2] || d[cur + len + 3] !== d[pos + len + 3]) break;
        len += 4;
      }
      while (len < maxLen && d[cur + len] === d[pos + len]) len++;
      if (len > bestLen) {
        bestLen = len; bestDist = dist;
        if (len >= maxLen || len >= goodLen) break;
      }
      cur = this.prev[cur];
    }
    return [bestLen, bestDist];
  }
}

// candidate match lengths for a longest match L: max length per length-symbol + L itself
function candidateLengths(L) {
  const out = [];
  for (let s = 0; s < 29; s++) {
    const top = Math.min(L, LEN_BASE[s] + (1 << LEN_EXTRA[s]) - 1);
    if (top >= 3 && (out.length === 0 || out[out.length - 1] !== top)) out.push(top);
  }
  if (out[out.length - 1] !== L) out.push(L);
  return out;
}

// ---- one DEFLATE block: optimal parse with given cost model ----
// `blk` is the block's data (positions relative to the block).
function encodeBlock(blk, litLens, distLens, matcher, maxChain, goodLen) {
  const n = blk.length;
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  // cost tables
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLens[i];
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = lenSymbol(l);
    lenCost[l] = litLens[257 + s] + LEN_EXTRA[s];
  }
  const distCost = new Float64Array(32769);
  for (let dist = 1; dist <= 32768; dist++) {
    const s = distSymbol(dist);
    distCost[dist] = distLens[s] + DIST_EXTRA[s];
  }
  // DP
  const cost = new Float64Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const from = new Int32Array(n + 1);
  const mlen = new Int16Array(n + 1);
  const mdist = new Int32Array(n + 1);
  matcher.reset();
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci === Infinity) continue;
    // literal
    const lc = ci + litCost[blk[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; from[i + 1] = i; mlen[i + 1] = 0; }
    // match (search before inserting this position, so it cannot match itself)
    if (i + 3 <= n) {
      const [L, D] = matcher.longest(blk, i, n, maxChain, goodLen);
      matcher.insert(blk, i);
      if (L >= 3) {
        const base = ci + distCost[D];
        for (const l of candidateLengths(L)) {
          const c = base + lenCost[l];
          if (c < cost[i + l]) { cost[i + l] = c; from[i + l] = i; mlen[i + l] = l; mdist[i + l] = D; }
        }
      }
    }
  }
  // reconstruct sequence
  const seq = [];
  let j = n;
  while (j > 0) {
    const f = from[j];
    if (mlen[j] === 0) seq.push([blk[f], 0, 0]);
    else seq.push([mlen[j], mdist[j], 1]);
    j = f;
  }
  seq.reverse();
  return seq;
}

// greedy lazy pass to collect frequencies (positions relative to the block).
function greedyFreq(blk, matcher, maxChain, litFreq, distFreq, goodLen) {
  const end = blk.length;
  matcher.reset();
  let inserted = 0;
  const ensureInserted = (upto) => {
    while (inserted < upto) {
      if (inserted + 3 <= end) matcher.insert(blk, inserted);
      inserted++;
    }
  };
  let i = 0;
  while (i < end) {
    ensureInserted(i);
    if (i + 3 <= end) {
      const [L, D] = matcher.longest(blk, i, end, maxChain, goodLen);
      if (L >= 3) {
        // lazy: check next position (table must hold i for a match at i+1)
        ensureInserted(i + 1);
        let L2 = 0;
        if (i + 1 + 3 <= end) [L2] = matcher.longest(blk, i + 1, end, maxChain, goodLen);
        if (L2 > L) {
          litFreq[blk[i]]++;
          i++;
          continue;
        }
        const s = lenSymbol(L);
        litFreq[257 + s]++;
        distFreq[distSymbol(D)]++;
        ensureInserted(i + L);
        i += L;
        continue;
      }
    }
    litFreq[blk[i]]++;
    i++;
  }
  litFreq[256]++; // end of block
}

function deflateOptimal(data, opts = {}) {
  const blockSize = opts.blockSize ?? 131072;
  const maxChain = opts.maxChain ?? 64;
  const goodLen = opts.goodLen ?? 258;
  const iterations = opts.iterations ?? 1; // DP passes after greedy
  const out = new BitW(data.length + 1024);
  const matcher = new Matcher(blockSize + 258);
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  let blockStart = 0;
  while (blockStart < data.length) {
    const blockEnd = Math.min(data.length, blockStart + blockSize);
    const isLast = blockEnd === data.length;
    const blk = data.subarray(blockStart, blockEnd);
    // pass 1: greedy frequencies
    litFreq.fill(0); distFreq.fill(0);
    greedyFreq(blk, matcher, maxChain, litFreq, distFreq, goodLen);
    // Honest cost model: every byte value present in the block must have a code, and
    // every length/distance symbol must cost something, or the DP "buys" them for free.
    for (let i = 0; i < blk.length; i++) if (litFreq[blk[i]] === 0) litFreq[blk[i]] = 1;
    for (let s = 257; s <= 285; s++) if (litFreq[s] === 0) litFreq[s] = 1;
    for (let s = 0; s < 30; s++) if (distFreq[s] === 0) distFreq[s] = 1;
    if (litFreq[256] === 0) litFreq[256] = 1;
    let litCount = 0;
    for (let i = 0; i < 288; i++) if (litFreq[i] > 0) litCount++;
    if (litCount < 2) { for (let i = 0; i < 288; i++) if (litFreq[i] === 0) { litFreq[i] = 1; break; } }
    let litLens = buildLengths(litFreq, 15);
    let distLens = buildLengths(distFreq, 15);
    let seq = null;
    for (let it = 0; it < iterations; it++) {
      seq = encodeBlock(blk, litLens, distLens, matcher, maxChain, goodLen);
      // rebuild frequencies from the sequence
      litFreq.fill(0); distFreq.fill(0);
      for (const [a, b, isMatch] of seq) {
        if (isMatch) { litFreq[257 + lenSymbol(a)]++; distFreq[distSymbol(b)]++; }
        else litFreq[a]++;
      }
      litFreq[256]++;
      for (let i = 0; i < blk.length; i++) if (litFreq[blk[i]] === 0) litFreq[blk[i]] = 1;
      for (let s = 257; s <= 285; s++) if (litFreq[s] === 0) litFreq[s] = 1;
      for (let s = 0; s < 30; s++) if (distFreq[s] === 0) distFreq[s] = 1;
      litLens = buildLengths(litFreq, 15);
      distLens = buildLengths(distFreq, 15);
    }
    // emit dynamic block with the final lengths and the sequence from the last DP
    // trim trailing zero lengths
    let hlit = 286;
    while (hlit > 256 && litLens[hlit] === 0) hlit--;
    hlit++; // number of lit codes = hlit+1... careful: HLIT field = #codes - 257
    let hdist = 29;
    while (hdist > 0 && distLens[hdist] === 0) hdist--;
    hdist++;
    // code-length code frequencies
    const clFreq = new Uint32Array(19);
    const allLens = [];
    for (let i = 0; i < hlit; i++) allLens.push(litLens[i]);
    for (let i = 0; i < hdist; i++) allLens.push(distLens[i]);
    // RLE encode the lengths
    const rle2 = [];
    let idx = 0;
    while (idx < allLens.length) {
      const v = allLens[idx];
      if (v === 0) {
        let run = 0;
        while (idx + run < allLens.length && allLens[idx + run] === 0) run++;
        let r = run;
        while (r >= 11) { const take = Math.min(r, 138); rle2.push([18, take]); r -= take; }
        if (r >= 3) { rle2.push([17, r]); r = 0; }
        while (r-- > 0) rle2.push([0, 0]);
        idx += run;
      } else {
        let run = 0;
        while (idx + run < allLens.length && allLens[idx + run] === v) run++;
        rle2.push([v, 0]);
        let rest = run - 1;
        while (rest >= 3) { const take = Math.min(rest, 6); rle2.push([16, take]); rest -= take; }
        while (rest-- > 0) rle2.push([v, 0]);
        idx += run;
      }
    }
    for (const [sym] of rle2) clFreq[sym]++;
    const clLens = buildLengths(clFreq, 7);
    let hclen = 19;
    while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
    const clCodes = canonicalCodes(clLens);
    const litCodes = canonicalCodes(litLens);
    const distCodes = canonicalCodes(distLens);
    // block header
    out.write(isLast ? 1 : 0, 1);
    out.write(2, 2); // dynamic
    out.write(hlit - 257, 5);
    out.write(hdist - 1, 5);
    out.write(hclen - 4, 4);
    for (let k = 0; k < hclen; k++) out.write(clLens[CL_ORDER[k]], 3);
    for (const [sym, extra] of rle2) {
      out.write(clCodes[sym], clLens[sym]);
      if (sym === 16) out.write(extra - 3, 2);
      else if (sym === 17) out.write(extra - 3, 3);
      else if (sym === 18) out.write(extra - 11, 7);
    }
    for (const [a, b, isMatch] of seq) {
      if (!isMatch) {
        out.write(litCodes[a], litLens[a]);
      } else {
        const ls = lenSymbol(a);
        out.write(litCodes[257 + ls], litLens[257 + ls]);
        if (LEN_EXTRA[ls]) out.write(a - LEN_BASE[ls], LEN_EXTRA[ls]);
        const ds = distSymbol(b);
        out.write(distCodes[ds], distLens[ds]);
        if (DIST_EXTRA[ds]) out.write(b - DIST_BASE[ds], DIST_EXTRA[ds]);
      }
    }
    out.write(litCodes[256], litLens[256]);
    blockStart = blockEnd;
  }
  out.align();
  // zlib wrapper
  const body = out.bytes();
  const z = new Uint8Array(body.length + 6);
  z[0] = 0x78; z[1] = 0x9c;
  z.set(body, 2);
  const ad = adler32(data);
  z[z.length - 4] = (ad >>> 24) & 255;
  z[z.length - 3] = (ad >>> 16) & 255;
  z[z.length - 2] = (ad >>> 8) & 255;
  z[z.length - 1] = ad & 255;
  return z;
}

// Dev prototype v1: decode + analyse + forms + minsum filter + zlib-9.
// My own code, written from the PNG spec; heuristics inspired by the kit's scale screen.
import { readFileSync, writeFileSync, mkdirSync, readdirSync, writeSync } from 'node:fs';
import { inflateSync, deflateSync } from 'node:zlib';
import { join } from 'node:path';

const ZOPF = { blockSize: 262144, maxChain: 1024, iterations: 1, goodLen: 128 };

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
function pngOf(chunks) {
  let size = 8;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(w, h, ct) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, w); v.setUint32(4, h);
  d[8] = 8; d[9] = ct;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, ct = 0, palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at+4], bytes[at+5], bytes[at+6], bytes[at+7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') { const dv = new DataView(data.buffer, data.byteOffset, 13); width = dv.getUint32(0); height = dv.getUint32(4); ct = data[9]; }
    else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[ct];
  const stride = width * ch;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) { for (let i = 0; i < stride; i++) samples[o+i] = raw[src+i] + (i >= ch ? samples[o+i-ch] : 0); }
    else if (ft === 2) { for (let i = 0; i < stride; i++) samples[o+i] = raw[src+i] + (y > 0 ? samples[p+i] : 0); }
    else if (ft === 3) { for (let i = 0; i < stride; i++) samples[o+i] = raw[src+i] + (((i >= ch ? samples[o+i-ch] : 0) + (y > 0 ? samples[p+i] : 0)) >> 1); }
    else { for (let i = 0; i < stride; i++) { const a = i >= ch ? samples[o+i-ch] : 0, b = y > 0 ? samples[p+i] : 0, c = y > 0 && i >= ch ? samples[p+i-ch] : 0; samples[o+i] = raw[src+i] + paeth(a, b, c); } }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(samples);
  else if (ct === 2) { for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) { rgba[d]=samples[s]; rgba[d+1]=samples[s+1]; rgba[d+2]=samples[s+2]; rgba[d+3]=255; } }
  else if (ct === 0) { for (let i = 0, d = 0; i < n; i++, d += 4) { const g = samples[i]; rgba[d]=rgba[d+1]=rgba[d+2]=g; rgba[d+3]=255; } }
  else if (ct === 4) { for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) { rgba[d]=rgba[d+1]=rgba[d+2]=samples[s]; rgba[d+3]=samples[s+1]; } }
  else { // palette
    for (let i = 0, d = 0; i < n; i++, d += 4) { const e = samples[i]; rgba[d]=palette[e*3]; rgba[d+1]=palette[e*3+1]; rgba[d+2]=palette[e*3+2]; rgba[d+3]= trns && e < trns.length ? trns[e] : 255; }
  }
  return { rgba, width, height };
}

function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d+3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d+1] || rgba[d] !== rgba[d+2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.entries()].map(([word, count]) => {
      const b = new Uint8Array(Uint32Array.of(word).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word, count };
    });
  }
  return { opaque, grey, colours };
}

function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d+3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d+1] << 8) | rgba[d+2];
    if (key === -1) key = v; else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d+3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d+1] << 8) | rgba[d+2];
    if (v === key) return null;
  }
  return key;
}

// minsum filter per row; returns raw filtered buffer
// Fused filtering: one pass over each row computes all five filters once and fills
// one output buffer per strategy (fixed 0/1/2/4, minsum, pairs, brute), each row by
// that strategy's own choice. Returns Map strategy -> filtered raw buffer.
function filterAll(samples, width, height, bpp, strategies) {
  const stride = width * bpp;
  const outs = new Map();
  for (const s of strategies) outs.set(s, new Uint8Array(height * (stride + 1)));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = Array.from({ length: 5 }, () => new Uint32Array(65536));
  const stamp = [0, 0, 0, 0, 0];
  const want = {
    fixed: strategies.filter((s) => typeof s === 'number'),
    minsum: strategies.includes('minsum'),
    pairs: strategies.includes('pairs'),
    brute: strategies.includes('brute'),
  };
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    // compute all five filters once, with minsum + pairs costs inline
    let minType = 0, minCost = Infinity;
    let pairType = 0, pairCost = Infinity;
    for (let t = 0; t < 5; t++) {
      const out = trial[t];
      if (t === 0) { for (let i = 0; i < stride; i++) out[i] = cur[i]; }
      else if (t === 1) { for (let i = 0; i < stride; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); }
      else if (t === 2) { for (let i = 0; i < stride; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]); }
      else if (t === 3) { for (let i = 0; i < stride; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1); }
      else { for (let i = 0; i < stride; i++) { const a = i >= bpp ? cur[i - bpp] : 0, b = prev === null ? 0 : prev[i], c = prev !== null && i >= bpp ? prev[i - bpp] : 0; out[i] = cur[i] - paeth(a, b, c); } }
      if (want.minsum || want.pairs) {
        let s = 0;
        for (let i = 0; i < stride; i++) { const v = out[i]; s += v < 128 ? v : 256 - v; }
        if (want.minsum && s < minCost) { minCost = s; minType = t; }
      }
      if (want.pairs) {
        const seenT = seen[t];
        const st = ++stamp[t];
        let n = 0;
        for (let i = 1; i < stride; i++) {
          const pair = (out[i - 1] << 8) | out[i];
          if (seenT[pair] !== st) { seenT[pair] = st; n++; }
        }
        if (n < pairCost) { pairCost = n; pairType = t; }
      }
    }
    for (const t of want.fixed) {
      const raw = outs.get(t);
      raw[at] = t;
      raw.set(trial[t], at + 1);
    }
    if (want.minsum) {
      const raw = outs.get('minsum');
      raw[at] = minType;
      raw.set(trial[minType], at + 1);
    }
    if (want.pairs) {
      const raw = outs.get('pairs');
      raw[at] = pairType;
      raw.set(trial[pairType], at + 1);
    }
    if (want.brute) {
      const raw = outs.get('brute');
      const before = raw.subarray(Math.max(0, at - 32768), at);
      let type = 0, best = Infinity;
      const rowBuf = new Uint8Array(stride + 1);
      for (let t = 0; t < 5; t++) {
        rowBuf[0] = t;
        rowBuf.set(trial[t], 1);
        const cost = deflateSync(rowBuf, before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
        if (cost < best) { best = cost; type = t; }
      }
      raw[at] = type;
      raw.set(trial[type], at + 1);
    }
  }
  return outs;
}

function encodeOne(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunkBytes = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    const strategies = form.colourType === 3 ? [0, 'minsum', 'pairs'] : [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];
    const raws = filterAll(form.samples, width, height, form.bpp, strategies);
    for (const s of strategies) {
      const raw = raws.get(s);
      const z = deflateSync(raw, { level: 6 });
      const bytes = z.length + chunkBytes;
      if (best === null || bytes < best.bytes) best = { bytes, z, raw, form, strategy: String(s) };
    }
  }
  // Final compression of the winning filtered data: my optimal-parse deflate vs zlib-9, take smaller.
  // Long hash chains pay off on small (palette/grey) raws and cost too much on big ones.
  const chain = best.raw.length <= 1048576 ? 1024 : 256;
  let z;
  try {
    const mine = deflateOptimal(best.raw, { ...ZOPF, maxChain: chain });
    const z9 = deflateSync(best.raw, { level: 9 });
    z = mine.length <= z9.length ? mine : z9;
  } catch {
    z = deflateSync(best.raw, { level: 9 });
  }
  const bytes = z.length + (best.form.plte ? 12 + best.form.plte.length : 0) + (best.form.trns ? 12 + best.form.trns.length : 0);
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', new Uint8Array(z)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return { png: pngOf(chunks), bytes, ct: best.form.colourType, filter: best.strategy, order: best.form.order ?? '' };
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i*3] = c.rgba[0]; plte[i*3+1] = c.rgba[1]; plte[i*3+2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s+1] = rgba[d+3]; }
    else { out[s] = rgba[d]; out[s+1] = rgba[d+1]; out[s+2] = rgba[d+2]; }
  }
  return out;
}

function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, order });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const t0 = Date.now();
  const { rgba, width, height } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const r = encodeOne(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), r.png);
  writeSync(1, id + ' ' + r.bytes + ' ct' + r.ct + ' ' + r.filter + ' ' + r.order + ' ' + ((Date.now() - t0) / 1000).toFixed(2) + 's\n');
}
