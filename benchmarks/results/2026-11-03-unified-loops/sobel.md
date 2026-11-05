# Keeping one call site in a fitted Sobel loop

The first unified optimizer emitted a counted loop and a scalar fallback for FFmpeg's fused Sobel row. Both contained the checked pixel call. Apple Clang 21 inlined that call in the original compiler's loop, but outlined it when the source contained two copies. The corrected planner offers a shared body when the unit-stride loop calls a helper and its unresolved accesses need only an entry span proof. The fit flag can bypass the eight input range predicates. The scalar comparisons, byte-value guard, call site and refusal edges stay in the original body. [Planner](../../../core/Vive/Core/Optimize/Loops/Ordered.lean) · [C range predicates](../../../core/Vive/Core/Native/ByteAccess.lean)

Each seed interleaved 18 paired blocks on four 1,918-pixel interior rows from the saved 1,920-wide gray frame. Each arm had to match every stock output byte. The table gives median generated-program runtime in ns/pixel. The original compiler is `794e55638`, the counted clone is `44509ba67`, and the shared body ships in `3b245f84b`. [Workload](../../cases/ports/ffmpeg/video/sobel_rows/case.toml) · [All ablation arms and paired intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/sobel-ablation.json.gz)

| Host and seed | Original | Counted clone | Shared body |
|---|---:|---:|---:|
| Apple M5 Max, 20261102 | 2.012 | 2.278 | 1.808 |
| Apple M5 Max, 7112026 | 1.953 | 2.251 | 1.766 |
| Xeon Platinum 8573C, 20261102 | 5.208 | 6.722 | 4.731 |
| Xeon Platinum 8573C, 7112026 | 5.588 | 6.750 | 4.795 |

The clone/shared-body paired time ratios were 1.26 and 1.28 on M5, and 1.39 and 1.45 on Xeon. All four 95% intervals excluded one. Inlining the full private pixel-helper tree reached 1.57–1.61 ns/pixel on M5 and took 6.99–7.18 ns/pixel on Xeon. Keeping one call site let each native compiler make its own inlining decisions. The final normal C export produced the measured shared-body assembly on M5 and the same executable text on Xeon.

The emitted worker matched the original over 1,440 additional calls with short views, different starting cursors and visible output canaries. Of 1,212 refusals, 684 had already written part of the row. The maintained regression also enters a loop twice with different bounds and checks that a fitted range still refuses an out-of-range byte value. [Checked re-entry fixture](../../../core/tests/integration/ordered_loops/transfers.vive) · [Reference and native comparison](../../../core/tests/integration/ordered_loops.py)

On M5 the shared loop still emits a scalar square root. Apple Clang reported a vectorization width of 16 for the handwritten C++ row, where the complete pixel computation is visible inside the loop. Packed checked stencil and byte-sink lowering remains tracked in [Vive issue 284](https://github.com/vive-code-lang/vive/issues/284).
