# Sobel bounds, packed rows and standalone square roots

Current Core computes how many iterations the three input views and destination can all support. Its unchecked accesses stay inside that prefix. The original scalar operations supply the refusal path. On the full HD Sobel replay every output pixel agreed with the retained FFmpeg image, including after we switched off packed arithmetic to measure bounds-check elimination on its own. [Iteration analysis](../../../core/Vive/Core/Optimize/Loops/Iteration.lean) · [Native loop lowering](../../../core/Vive/Core/Native/LoopLanes.lean) · [Bounds issue](https://github.com/vive-code-lang/vive/issues/279)

| Same Xeon, 1,078 complete rows | Marked instructions | Instructions per pixel | Emitted object text |
| --- | ---: | ---: | ---: |
| Frozen compiler and row | 256,596,983 | 124.10 | 1,197 bytes |
| Current, original checked scalar path only | 262,798,622 | 127.10 | 1,210 bytes |
| Current, scalar loop over the proved prefix | 203,968,429 | 98.65 | 2,116 bytes |
| Current, normal packed lowering | 35,494,460 | 17.17 | 3,368 bytes |

The two interventions altered only the selectable native paths in the current emitted C. Hoisting the bounds tests saved 22.4% of scalar instructions. Packed arithmetic and the byte output account for the larger gain in the normal build. Text size includes all executable sections in the row object and excludes the host. Every arm matched all 2,067,604 interior bytes. Across independently shortened top, middle, bottom and output views, 460 calls succeeded and 1,442 refused. In 1,064 refusals at least one output byte had already been written. Each arm preserved the exact expected prefix and every later sentinel. Another 48 overlapping-read and unusual-offset cases agreed across the four arms.

The timings and counters measure different boundaries. With native CPU flags and the stock-checked input corpus from the row benchmark, each seed timed one 1,918-pixel fused row. On M5 Max, Vive took 0.808 / 0.810 ns per pixel, C++ 0.545 / 0.545 and Rust 0.527 / 0.528. On Xeon the corresponding values were 0.792 / 0.819, 0.717 / 0.720 and 2.224 / 2.227. These are isolated row times. The full-frame instruction counts above use the same Clang 18.1.3 x86-64-v3, FMA and math-errno settings for all four builds. [Row corpus](../../cases/ports/ffmpeg/video/sobel_rows/case.toml) · [Original full-frame client](../../studies/core/checked_lanes/fixtures/hd_row.c)

## What still depends on the target profile

On Xeon, the current Clang FMA and explicit AVX2/FMA builds contained packed multiply-add and square-root instructions. They took 29.55 and 17.24 marked instructions per pixel. The baseline x86-64 build with ordinary math-errno took 69.23. With AVX and FMA explicitly disabled and math-errno disabled, the generic build took 61.46. The corresponding GCC 13 counts were 70.1, 70.1, 87.1 and 89.1. All 18 source/compiler/profile combinations matched the complete image. On M5 the native build emitted four-lane square root and multiply-add.

The original 12,576 observations of returns, output bytes, aliasing, errno, exceptions, x87 and MXCSR state matched for **each** of the frozen and current issuers (25,152 comparisons). Under QEMU, 12 generic CPU-mask runs per issuer also matched the full image and the recorded feature probe. The configurations included Nehalem, Haswell, and Haswell with either AVX or XSAVE masked, across the original compiler/runtime combinations. These establish safe fallback. The measured generic Clang product still took 3.6× the instructions of the AVX2/FMA product on the same host. [Target-profile issue](https://github.com/vive-code-lang/vive/issues/284) · [Original CPU and libm evidence](../../studies/core/checked_lanes/README.md)

## Standalone square-root maps

The single-operation map uses a different path from the fused Sobel expression. On the original finite panel, each entry below is marked instructions per element over 131,072 element evaluations.

| Operation | Clang frozen | Clang current | GCC frozen | GCC current | Native Rust control |
| --- | ---: | ---: | ---: | ---: | ---: |
| Float32 square root | 6.012 | 3.762 | 9.265 | 0.638 | 0.638–0.640 |
| Float64 square root | 6.012 | 3.762 | 31.453 | 1.263 | — |

The current Clang roots still use scalar square roots. GCC emits packed square root for both widths. Given an unused byte capture, the map frontend keeps typed element reads and writes. That trial moved Clang to 3.763 instructions per element at either width. The machine code remained scalar. Across 92 panels the original client verified every output byte, returned count and sticky MXCSR, including NaNs at the first, middle and last element and captured NaNs. With a captured NaN the current chained Clang map took 7.513 instructions per element versus 9.013 frozen. GCC’s chain rose from 10.266 to 12.011. Keep the exceptional-input measurements when changing finite-lane recognition. [Square-root issue](https://github.com/vive-code-lang/vive/issues/282) · [Original map and controls](../../studies/core/checked_lanes/fixtures/ieee)

The current issuer and suite were `5a2bdc685`. The frozen issuer was `36e7c6ace`, with the same Core tree as `c6014b6e7`. Elapsed rows used 24 paired blocks per seed, Apple Clang 21 on M5, Clang 18.1.3 on Xeon, and Rust 1.88.0. Restore the CPU probes, original-observation results, disassembly, per-block clocks and path controls with `python3 scripts/artifacts.py restore core-sobel-current-replay --from release`. [Raw qualification](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-sobel-current-replay-20261106.tar.gz)
