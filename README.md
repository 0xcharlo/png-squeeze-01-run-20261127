# png-squeeze-01-run-20261127 — a lossless PNG squeezer

One program, `main.ts` (Node 22, built-ins only), that answers a set of eight
1280×720 screenshots: it reads each stored PNG at `/input/<id>/image.png` and
writes a smaller, pixel-exact PNG to `/output/<id>/image.png`.

## How it works

1. **Decode** the stored input PNG (colour type 6, unfiltered rows) to RGBA.
2. **Reduce the form**: a palette (type 3) when the image holds at most 256
   colours — tried in two orders, by count and by luminance, transparent
   entries first so `tRNS` stays short; grey (type 0) or grey+alpha (type 4)
   when every pixel is grey; RGB (type 2) or RGBA (type 6) otherwise, with the
   alpha channel dropped when every pixel is opaque and a `tRNS` transparent
   key when exactly one transparent value exists. Fully transparent pixels
   keep their colour exactly.
3. **Filter selection**: one fused pass over each row computes all five PNG
   filters once and fills one output buffer per strategy — fixed None/Sub/Up/
   Paeth, per-row minimum-sum, per-row fewest-distinct-pairs, and per-row brute
   force weighed by a real level-4 deflate of the row after the previous
   32 KiB. Every candidate is weighed by a level-6 deflate and the smallest
   wins.
4. **Final compression**: an optimal-parse DEFLATE in the manner of zopfli,
   written from scratch for this entry — hash-chain lazy matching for the
   frequencies, then a shortest-path parse over 256 KiB blocks with dynamic
   Huffman codes (length-limited to 15 bits, rebuilt once from the parse).
   The chain is bounded (1024 on small inputs, 256 on large ones) with a
   fixed good-match cutoff, so the work — and the output — is fully
   deterministic. If the optimal parse ever loses to zlib level 9 on the same
   data, the zlib stream is used instead.

## How it beats the house baseline

The baseline (`fixed-paeth 1.0.0`) writes every screenshot as RGBA, every row
Paeth-filtered, zlib level 9. This entry beats it on all three axes: colour
form (palette/grey/RGB instead of always RGBA), per-row filter choice
(including plain unfiltered rows, which win outright on rich and
transparent-background captures), and a stronger deflate (optimal parsing
instead of zlib's greedy matcher).

## Practice-set results (kit scorer, 8 instances)

| instance | theme | bytes | points (of 1000) |
|----------|-------|-------|------------------|
| i001 | flat | 11,912 | 747 |
| i002 | rich | 51,852 | 706 |
| i003 | alpha | 100,473 | 713 |
| i004 | grey | 100,890 | 725 |
| i005 | flat | 16,238 | 753 |
| i006 | rich | 172,196 | 714 |
| i007 | alpha | 60,935 | 701 |
| i008 | grey | 23,871 | 740 |

**Total score: 724,781** (house baseline `fixed-paeth 1.0.0`: 420,399 on the
same set). All 8 instances answered in the stated format.

Runtime over the 8 practice images: ~33 s on one shared CPU (limit 60 s);
two runs write byte-identical output (verified). No clock, no randomness, no
network, no files outside `/bot`, `/input`, `/output`, `/tmp`.

## Run

```
node /bot/main.ts
```

`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override `/input` and `/output`
(the kit's local grading uses them).

Built for the make.fun bounty — play along: https://make.fun/r/7n8phv37
