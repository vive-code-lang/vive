# DocID ordering and PNG Paeth on M5 Max and Xeon

The current byte comparator meets #86’s 40-byte Xeon goal. Equal keys and final-byte mismatches take about 4.5 ns, and early mismatches are faster than the frozen version. On M5, an early mismatch costs 7–15% more than the frozen version but still beats both native controls. The 9–21 byte storage keys in #294 have a different length and mismatch distribution. These results concern the recorded 40-byte IDs. [DocID issue](https://github.com/vive-code-lang/vive/issues/86) · [Short Regolith keys](https://github.com/vive-code-lang/vive/issues/294)

Each cell gives the medians from two independent seeds. The three ratio columns use paired blocks. Lower is faster.

| CPU | Workload | Current Vive | Current / frozen Vive | Current / C++ | Current / Rust |
| --- | --- | ---: | ---: | ---: | ---: |
| M5 Max | DocID early, ns/decision | 2.49 / 2.27 | 1.145 / 1.074 | 0.947 / 0.853 | 0.936 / 0.860 |
| M5 Max | DocID equal, ns/decision | 2.88 / 2.90 | 1.055 / 0.942 | 0.996 / 1.004 | 1.000 / 0.997 |
| M5 Max | DocID late, ns/decision | 3.02 / 3.05 | 0.941 / 0.942 | 1.030 / 0.984 | 1.022 / 1.022 |
| Xeon | DocID early, ns/decision | 3.73 / 3.74 | 0.932 / 0.943 | 0.779 / 0.788 | 0.883 / 0.880 |
| Xeon | DocID equal, ns/decision | 4.48 / 4.47 | 0.731 / 0.640 | 0.969 / 0.971 | 0.940 / 0.941 |
| Xeon | DocID late, ns/decision | 4.49 / 4.48 | 0.660 / 0.661 | 0.912 / 0.897 | 0.940 / 0.926 |
| M5 Max | RGBA8 Paeth, ns/byte | 0.852 / 0.857 | 0.758 / 0.755 | 0.868 / 0.865 | 0.865 / 0.863 |
| Xeon | RGBA8 Paeth, ns/byte | 1.219 / 1.212 | 0.841 / 0.839 | 1.014 / 1.014 | 1.148 / 1.143 |

The benchmark used the compiler and library together from each revision, frozen `36e7c6ace` and current `2ad862ae0`. Both ran the current corpus and the same C++ and Rust controls. Each seed (143063 and 7112026) ran 24 paired blocks, with a 4 ms target per sample and native CPU flags. The M5 Max used Apple Clang 21.0.0, the Xeon Platinum 8573C used Clang 18.1.3 on logical CPU 12, and both used rustc 1.88.0. Core Reference matched unsigned byte-list ordering at every tested mismatch and prefix. A separate native two-window client checked 20,391 valid comparisons including 8,391 overlapping nonempty windows. All 133,019 invalid calls preserved the caller’s output sentinel. [Benchmark runner](../../README.md) · [Reference oracle](../../../core/bench/byte-order/Reference.lean)

## What the PNG row costs in the decoder

Core’s general interleaved-recurrence optimization computes the four RGBA8 channel predictions in parallel while preserving Paeth’s tie order. Disassembly shows four widened lanes on both machines. The isolated row improved 24% on M5 and 16% on Xeon. Xeon remains 14–15% slower than Rust’s isolated row. The registered FFmpeg experiment below measures how much changing this one row implementation moves a full decode. [Optimizer change](https://github.com/vive-code-lang/vive/commit/c508c3c53) · [PNG issue](https://github.com/vive-code-lang/vive/issues/84)

On Xeon, two FFmpeg 8.1.1 builds differed only in which implementation handled Paeth on ordinary four-byte pixels after the first row. One used checked Vive throughout. The other called FFmpeg’s own native filter for those rows. Both decoded the same 512 × 384 packets on one pinned CPU. Each of two seeds scheduled 12 balanced paired blocks. Pixels matched the independent RGBA inputs before timing. The fixtures cycle through the five filters. Exactly 76 of 384 ordinary rows select Paeth in these images.

| Full decode, Xeon | Native Paeth / checked Vive, seed 1 | Seed 2 |
| --- | ---: | ---: |
| Repeating RGBA, ordinary rows | 0.9940 | 0.9911 |
| Noisy RGBA, ordinary rows | 0.9991 | 0.9994 |
| Repeating RGBA, Adam7 control with identical filter routing | 1.0039 | 1.0065 |

Using FFmpeg’s native filter saved under 1% in both ordinary images. This comparison is specific to FFmpeg’s native filter and these fixtures’ rotating filter distribution. We kept the row benchmark and declined a PNG-specific compiler change. A representative decode in which Paeth accounts for a larger share of time would justify reopening the decision.

The separate M5 stock-versus-checked comparison exercised all registered filter changes together. Across eight combinations of content, size and interlacing, paired checked/stock ratios ranged from 0.984 to 1.084. The largest was the 512 × 384 repeating ordinary image, at 0.4365 versus 0.3964 ms. On this machine Vive already wins the isolated Paeth row. The direct independent filter oracle also passed 4,559 calls across six pixel widths, including 4,080 partial-width or longer-view cases and 17 refusals with unchanged outputs. The registered builds agreed on all 41 PNG/APNG fixtures. [Registered decoder and timing harness](https://github.com/vive-code-lang/vive/blob/2ad862ae07b330b8c987023b53236281480673d6/ports/ffmpeg/upstream/png_timing.py)

Restore the per-block samples, disassembly, correctness results and decoder substitution with `python3 scripts/artifacts.py restore core-docid-paeth-replay --from release`. The archive includes the frozen-source export helper and separate toolchain and flag records for the microbenchmarks and registered decoder. [Raw qualification](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-docid-paeth-replay-20261106.tar.gz)
