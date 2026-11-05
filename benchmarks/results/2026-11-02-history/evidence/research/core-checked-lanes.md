# Checked Sobel, IEEE and byte arithmetic on Xeon

The frozen Core compilers produced the same instruction count in all 62 paired observations. All 18 distinct linked executables and libraries compared byte-for-byte. The gaps below were present both before and after unification.

| Full Clang observation | Pre / post | Original checked treatment | C++ | Rust |
| --- | ---: | ---: | ---: | ---: |
| Fused gray Sobel, GNU math-errno, Ir/interior pixel | 125.106 | 25.716 | 15.362 | 25.672 |
| Fused gray Sobel, `-fno-math-errno -mfma`, Ir/interior pixel | 108.10 | 31.72 on the projected-sink treatment | 15.36 | 25.67 |
| Finite checked binary32 sqrt, Ir/element | 6.012 | 0.641 | 6.013 ordinary, 0.763 explicit AVX | 0.640 |
| Finite checked binary64 sqrt, Ir/element | 6.012 | 1.267 | — | — |
| Guarded two-view byte sum, Ir/output byte | 20.053 | 0.475 | 12.064 | 9.063 |
| Two-view XOR, Ir/output byte | 0.188 | 0.188 | 0.186 | 0.182 |

The source-built historical programs reproduced all 202 original instruction observations exactly. Two cut-stencil traces were present in both original packages, giving 200 distinct traces. Fresh runs of the frozen issuers and independent controls produced another 202 observations. The programs ran on a Linux x86-64 Xeon Platinum 8573C with Clang 18, GCC 13, Rust 1.88 and Valgrind 3.22. The pre-unification revision was `b5df8260c` and the post-unification revision was `c6014b6e7`.

The checked Sobel row from the joined `adad55a7` compiler reaches packed gradient loads, packed FMA and packed square root. Both frozen Clang rows reach scalar FMA. The full marked client checked all 2,067,604 interior pixels against the actual FFmpeg 8.1.1 output. The historical stencil choices change integer gradient width, loop shape, target dispatch and libm policy independently. All marked comparisons use fused binary32 magnitude.

The finite f32 and f64 map roots use scalar `vsqrtss` and `vsqrtsd` in the two frozen Clang libraries. The earlier checked treatment emits `vsqrtps` and `vsqrtpd` as well as the scalar fallback. Captured-NaN input on the f32 chain favors the frozen compilers at 9.013 Ir/element against the earlier treatment's 39.018. The full original map panel includes seven exported roots and 131,072 elements per observation.

The guarded byte sum uses scalar loads in both frozen programs. The historical compiler emits packed byte addition with comparison masks and group tests before storing. This valid full-image workload masks each input byte to six bits. The XOR control also checks against the actual FFmpeg C blend callback and includes its real SSE2 and AVX2 assembly entries.

## Floating-point policy checks

The original, source-built and shipping strict-libm pairs each covered 25,152 native observations. Every compared status, destination byte, `errno`, MXCSR value, x87 state and exception matched. The historical first-dispatch Clang program linked with compiler-rt reproduced two SIGILL outcomes on masked Haswell configurations. The corrected issuer entered its named FMA helper only when AVX was usable. Both frozen compilers completed all 24 configurations and pixel checks.

The retained source deltas applied to two public Git bases matched 5,590 compiler inputs across 15 historical roles, including the first experimental stencil's five recorded working edits. Prepared normal marked commands took 0.44–1.77 seconds for the bounded 512-element IEEE map or four full image rows. A separate four-control XOR qualification configured and built against the pinned FFmpeg source in 8.48 seconds and repeated in 0.91 seconds with its products prepared. Compiler and FFmpeg preparation are outside the guest instruction count.

[Source roles, raw observations, physical code comparison and functional witnesses](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-checked-lanes.json.gz) · [Run and select the studies](../../../studies/core/checked_lanes/README.md)
