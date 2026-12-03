# Checking host overlap with an unsigned offset

A public Vive entry checks that writers and result words are disjoint from other live views. Each overlap test now compares one unsigned offset against a combined width. For two nonempty valid ranges, the second range’s last byte must be at or above the first base and below that base plus the combined width. If the combined width overflows, two valid ranges of those lengths must overlap. Empty ranges do not intersect.

This changed the complete four-view, two-result success call from 15.94–16.12 ns to 10.57–10.94 ns across three matched function placements. A byte-frame entry with two result words fell from 8.12–8.18 ns to 5.68–5.76 ns. All six mixed-view and byte-frame cases, including refusal after a byte store, had lower median time at every placement. Small binary searches were sensitive to placement. At residue 16 the 64-word binary search slowed 7.5%, and the 4,096-word search slowed 3.5%. The 65,536-word binary search was faster at all three residues.

## Whole-call measurements

The table reports median paired candidate/parent time with inclusive quartiles. A ratio below 1 means the candidate took less time. Residue is the public function’s actual address modulo 64, verified from each executable’s symbol table.

| Workload | Address 0 | Address 16 | Address 32 |
|---|---:|---:|---:|
| Limit | 0.993 [0.937, 1.043] | 0.948 [0.879, 0.991] | 0.960 [0.918, 1.023] |
| Backward cursor | 0.952 [0.933, 0.987] | 0.920 [0.891, 0.932] | 0.917 [0.899, 0.957] |
| Scalar limit control | 1.000 [0.985, 1.161] | 1.000 [0.968, 1.186] | 1.000 [0.876, 1.123] |
| Lower bound, 64 words | 0.914 [0.912, 0.935] | 0.962 [0.926, 0.968] | 0.914 [0.913, 0.917] |
| Lower bound, 4,096 words | 0.944 [0.919, 0.951] | 0.959 [0.943, 0.964] | 0.951 [0.932, 0.955] |
| Lower bound, 65,536 words | 0.961 [0.948, 0.986] | 0.961 [0.941, 0.971] | 0.962 [0.946, 0.976] |
| Upper bound, 64 words | 0.924 [0.921, 0.925] | 0.932 [0.930, 0.948] | 0.924 [0.921, 0.939] |
| Upper bound, 4,096 words | 0.953 [0.943, 0.954] | 0.958 [0.929, 0.966] | 0.951 [0.928, 0.969] |
| Upper bound, 65,536 words | 0.927 [0.916, 0.933] | 0.922 [0.903, 0.935] | 0.920 [0.914, 0.927] |
| Binary search, 64 words | 0.947 [0.877, 1.019] | 1.075 [1.026, 1.116] | 0.909 [0.850, 0.972] |
| Binary search, 4,096 words | 0.963 [0.939, 1.002] | 1.035 [1.006, 1.050] | 0.958 [0.939, 0.994] |
| Binary search, 65,536 words | 0.955 [0.941, 0.971] | 0.976 [0.967, 0.990] | 0.958 [0.948, 0.999] |
| Mixed views, success | 0.661 [0.647, 0.674] | 0.683 [0.662, 0.694] | 0.675 [0.648, 0.693] |
| Mixed views, writer overlaps input | 0.748 [0.729, 0.781] | 0.751 [0.740, 0.767] | 0.752 [0.740, 0.771] |
| Mixed views, word count overflows | 0.849 [0.845, 0.851] | 0.849 [0.823, 0.849] | 0.849 [0.834, 0.882] |
| Byte frame, success | 0.699 [0.691, 0.739] | 0.706 [0.687, 0.737] | 0.708 [0.691, 0.738] |
| Byte frame, overlapping results | 0.953 [0.918, 1.086] | 0.897 [0.886, 0.923] | 0.914 [0.889, 0.999] |
| Byte frame, refusal after write | 0.689 [0.679, 0.695] | 0.685 [0.680, 0.688] | 0.702 [0.685, 0.715] |

Each of the 54 cells contains 32 two-arm blocks, balanced 16 in each order. Search samples use 32,768 calls each. Scalar and fixed-frame samples use 131,072 calls. The timer includes the external entry, its computation and result consumption. Inputs are prepared in advance. This compares two Vive implementations on a single CPU. It measures C-entry costs and does not measure query-node throughput. The scalar limit control does not call the range helper. Its interquartile range includes 1 at each placement. [3,456 observations](results/range-offset.tsv) · [Symbol addresses and sizes](results/range-offset-layout.tsv) · [Environment](results/range-offset-environment.json) · [Original host and language comparisons](HOST.md)

The candidate is `004fb2b` and its parent is `dacf037`. The frozen parent compiler inputs match `96ea31c`. For all eight procedures both compilers emitted byte-identical C. Parent and candidate shared the clock, bridge and optimization flags and differed in the included range helper. The assembler placed public functions at three offsets while keeping the same offset for each pair. The compiler tests and fixtures passed with 5,152 candidate public theorem declarations audited. A C oracle using 128-bit arithmetic agreed on 128,561 address/extent combinations under GCC and Clang, including 57,427 admitted disjoint pairs. Source building and the C toolchain remain outside the Lean theorem. [Proof](../../Vive/Core/ByteRanges.lean) · [Native oracle](../byte-views/ranges.c)

To reproduce, set `PARENT` and `CANDIDATE` to their built Core directories. Set `DEFRADB` to the absolute path of `ports/defradb` in a Vive checkout at `2c77020`. The harness uses both revisions’ compiler executables and runtime headers. Run from `core/` on Linux with Clang 18.1.3, GNU binutils, and a chosen CPU.

```sh
CC=clang python3 bench/read-span/timing/measure_ranges.py \
  --parent "$PARENT" --candidate "$CANDIDATE" --ports "$DEFRADB" \
  --parent-revision dacf037b36e7b2606337b9513889e13c026836a2 \
  --candidate-revision 004fb2ba403b27049f1163bc4f517b778ac8408a \
  --port-revision 2c77020fb8d22f93370182dec1376c52d8c56313 --cpu "$CPU" --out /tmp/vive-range-timing
```
