# Elapsed time for checked map and byte-sum calls

Both frozen issuers took about four times as long as Rust for the Clang-built finite square-root map and about five times as long for the GCC build. The source-built historical packed issuer matched Rust under both host compilers. This elapsed result agrees with the separate packed-versus-scalar instruction comparison.

| Full Xeon schedule, median elapsed / Rust | Historical selected | Pre-unification | Post-unification |
| --- | ---: | ---: | ---: |
| Finite f32 square root, Clang | 0.997 | 4.001 | 4.004 |
| Finite f32 square root, GCC | 1.000 | 4.998 | 5.000 |
| Byte sum, Clang, complete success | 0.067 | 1.993 | 1.994 |
| Byte sum, Clang, middle refusal | 0.065 | 1.992 | 1.994 |
| Byte sum, Clang, first overflow | 1.074 | 0.793 | 0.789 |
| Byte sum, GCC, complete success | 0.148 | 1.735 | 1.712 |
| Byte sum, GCC, middle refusal | 0.176 | 1.708 | 1.711 |
| Byte sum, GCC, first overflow | 1.213 | 0.788 | 0.782 |

The historical byte-sum optimization helps long accepted prefixes. An overflow on the first element instead favors the frozen scalar path. The measured clients preserve complete destination contents, including the unmodified suffix after the middle refusal. The square-root client checks 32,768 output bytes and sticky MXCSR before and after timing.

The original complete tapes contain 404 finite-map children across 96 admitted groups and 1,856 byte-sum children across 288 admitted groups. An earlier interrupted byte run contributed 1,008 children and 175 admitted groups. The fresh historical source builds completed the same full accepted schedules in 384 and 1,244 children. The frozen pair with C++ and Rust completed them in 388 and 1,236 children. Two bounded seeds exercised all eight geometries, and the two prepared default commands completed in 0.303 and 0.306 seconds.

The full source schedules run 8,192 calls per complete map and 1,048,576 calls for first-element overflow. The bounded commands use the same checked inputs and process boundary with fewer repetitions. The measured host was a Linux x86-64 Xeon Platinum 8573C. Rust was 1.88.0 and the frozen compiler revisions were `b5df8260c` and `c6014b6e7`.

[Original grades and all fresh child observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-checked-lane-clocks.json.gz) · [Select the normal and original clock schedules](../../../studies/core/checked_lanes/CLOCKS.md)
