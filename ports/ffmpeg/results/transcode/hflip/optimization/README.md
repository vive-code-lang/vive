# Reversing a row of packed pixels

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../../../../core/runtime/README.md)

Two checked source formulations run with the published compiler. The first passes exact-length windows to scalar loops and expresses the last legal RGB offset explicitly. It matches the independent C control on all six Apple M5 Max row shapes (0.966–1.056× C time). The second packs four RGB pixels at once. It is faster than C for those three M5 RGB shapes. On an Intel Xeon 8573C the bounded loop takes 1.03–1.52× C for RGB and 1.51–2.44× for planar bytes. [Bounded source](bounded.vive) · [Four-pixel source](packed4.vive) · [Independent C](../../../../authoring/hflip/first.c)

In the **Reverse map** arm, Core checked the map’s expanded reference procedure and compiled its word-identity mapper. The C traversal called that compiled mapper for each element. The published, bounded and packed-four Vive arms ran their hand-written loops. [Reference procedure](https://github.com/vive-code-lang/vive/blob/31769c3efd6e0a78b51ccdb002dc48a0abd6c404/core/Vive/Values/ByteMap.lean) · [Native emitter](https://github.com/vive-code-lang/vive/blob/31769c3efd6e0a78b51ccdb002dc48a0abd6c404/core/Vive/Values/CByteMap.lean)

The reverse-map arm reads its source backwards and writes its destination forwards. For RGB on M5 it takes 0.21–0.40× independent C. On Xeon it takes 0.41–0.60× C. That row improvement carries through the two long RGB24 QTRLE commands on M5, at 0.853× and 0.850× the bounded source. The one-frame input and both planar MPEG-4 commands show no clear corresponding improvement over bounded source.

## Direct rows

Values are median within-block elapsed-time ratios to the independent C row. Lower is faster. Every variant uses the same five-arm process, a checked external call, two alternating guarded buffers and a complete pixel oracle. Every host/shape has twenty counterbalanced blocks, targeting 8 MiB written per observation. The arms occur four times in every position and every ordered pair occurs four times per shape. The three-byte rows preserve RGB channel order. U8 rows reverse individual plane samples. [Original ABI driver](../bench_row.c) · [Five-arm runner](row_cohort.py) · [Per-shape quartiles and median nanoseconds](rows-summary.json)

| Host | Row | Published Vive | Bounded source | Packed four | Reverse map |
| --- | --- | ---: | ---: | ---: | ---: |
| M5 | 32 × 3 | 1.422 | 1.010 | 0.763 | 0.399 |
| M5 | 383 × 3 | 1.547 | 0.966 | 0.588 | 0.245 |
| M5 | 384 × 3 | 1.615 | 1.015 | 0.645 | 0.213 |
| M5 | 160 × 1 | 2.465 | 1.056 | 1.074 | 1.104 |
| M5 | 319 × 1 | 2.535 | 0.980 | 0.938 | 1.034 |
| M5 | 320 × 1 | 3.924 | 1.040 | 1.100 | 1.064 |
| Xeon | 32 × 3 | 2.695 | 1.520 | 1.106 | 0.595 |
| Xeon | 383 × 3 | 4.660 | 1.031 | 0.954 | 0.437 |
| Xeon | 384 × 3 | 4.679 | 1.104 | 0.971 | 0.414 |
| Xeon | 160 × 1 | 2.813 | 2.437 | 2.478 | 0.983 |
| Xeon | 319 × 1 | 3.149 | 1.507 | 1.544 | 0.917 |
| Xeon | 320 × 1 | 3.880 | 1.970 | 2.041 | 0.922 |

M5 used Apple Clang 21.0.0 at `-O3`. Linux used Ubuntu Clang 18.1.3 at `-O3 -march=x86-64-v3` with the driver pinned to CPU 42 on physical core 21. CPU 43 is its sibling. For the 384-pixel RGB row, reverse-map/C was 0.213 [0.185, 0.237] on M5 and 0.414 [0.406, 0.416] on Xeon. Bounded/C for that row was 1.015 [0.988, 1.059] and 1.104 [1.042, 1.252], respectively. [M5 raw observations](rows-m5.tsv) · [M5 UTC and flags](rows-m5.json) · [Xeon raw observations](rows-f89.tsv) · [Xeon UTC, affinity and flags](rows-f89.json)

## Complete commands on Apple M5 Max

Each input uses the real public CLI. Stock FFmpeg, the independent C replacement, the published checked row, both source controls and the reverse map use the same warmed input and write the complete decoded stream to `/dev/null`. The clock includes process startup, demux, decode, filtering, output and exit. Every workload has 24 matched six-arm blocks, 720 timed processes in total. Every arm occurs four times in every position and immediately precedes each other arm four times per workload. [720 raw command observations](commands-m5.tsv) · [Times, execution orders and ratio quartiles](commands-m5.json)

| Input | Stock ms | C ms | Published / C | Bounded / C | Packed four / C | Reverse map / C [P25, P75] | Reverse map / bounded [P25, P75] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| qtrle-short | 9.72 | 9.51 | 1.001 | 0.947 | 0.971 | 0.968 [0.939, 0.990] | 0.999 [0.947, 1.065] |
| qtrle-delta | 12.23 | 12.48 | 1.042 | 0.988 | 0.923 | 0.840 [0.764, 0.869] | 0.853 [0.788, 0.874] |
| mpeg4-reordered | 14.22 | 13.63 | 1.035 | 0.993 | 0.984 | 1.000 [0.963, 1.028] | 1.020 [0.980, 1.064] |
| qtrle-odd | 12.46 | 12.88 | 1.016 | 0.974 | 0.886 | 0.818 [0.776, 0.876] | 0.850 [0.801, 0.879] |
| mpeg4-odd | 14.49 | 14.30 | 1.006 | 0.958 | 0.960 | 0.951 [0.884, 1.003] | 1.018 [0.960, 1.066] |

The RGB MOVs contain one 32×24 frame or 96 frames at 384×216 and 383×215. Both long MOVs include eight key frames, 61 partial deltas and 27 duplicates. The two planar inputs contain 72 MPEG-4 frames at 320×192 and 319×191 with B-frame reordering. Only the M5 host ran the complete command cohort.

## Admission and provenance

- **Direct memory safety.** All five row implementations passed 874 scalar-oracle reversals and 1,754 refusals under macOS ASan/UBSan. Tests cover protected-page ends, short buffers, overlap, invalid layout, length overflow, padding and an unchanged result/destination on refusal. Both timing hosts also checked all five arms against their six shapes before measuring.
- **Registered custody and failures.** Each of the bounded, packed-four and reverse-map candidates ran with ordinary and sanitized public and diagnostic clients. Each returned the same 20 byte comparisons, nine real error/unsupported outcomes and three injected row refusals as the frozen release. Negative RGB stride, odd planar chroma, delayed B pictures and truncated input are included. An injected failure withholds the current frame while keeping earlier complete frames. [Shared results and per-profile scope](functional.json) · [Frozen independent-C qualification](../bench-first-grade.json)
- **Full benchmark streams.** Every filtered arm matched independent coordinate reversal for five streams totaling 60,839,784 bytes per arm. Lossless RGB inputs also matched the authored original pixels. The lossy MPEG-4 oracle uses stock decoded pixels in display order. [Inputs, frame counts and output bytes](functional.json) · [Original fixture generator](../../../../authoring/transcode/hflip_bench.py)

The checked application and published row use `abffd1d6fa7d217657169c0d8a30acccc1e43e0b`. The independent C row was frozen at `a6641913c825a7ade4c8180b6729bba1cdb4bcd6`. The ordinary sources were exported by nativeC at `3859745a7f5d4e7df23629f502516a61c447a75a`. The measured reverse-input compiler was a scratch extension of `a6641913c825a7ade4c8180b6729bba1cdb4bcd6`. The integrated compiler and application emit byte-identical C for the complete measured row. The measured program declared `reverse u8 u8` and `reverse u24le u24le` maps with the library’s word-identity transform. Native FFmpeg is pinned to n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Checked command variants replace just the row object and reuse all 36 other objects, the original G.711 archive and the original FFmpeg libraries byte for byte. The sanitizer qualification covers the client and generated row. The prebuilt FFmpeg libraries retain their release flags. [Integrated compiler](https://github.com/vive-code-lang/vive/commit/31769c3efd6e0a78b51ccdb002dc48a0abd6c404) · [Integrated application](https://github.com/vive-code-lang/vive/commit/c56d857e867ddf70d6eb23678b0544372bf99bb4) · [Shared relink method](../bench_control.py) · [Code generation and replay](reproduce.md)
