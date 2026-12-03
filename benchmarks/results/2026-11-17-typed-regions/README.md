# Typed regions in planar RGB conversion

The [Surface converter](https://github.com/vive-code-lang/vive/blob/7d4c04a08f76d2bfdc5a3d43644addc1c563525d/ports/ffmpeg/swscale/direct_rgb.vive) writes each channel of a checked pixel window separately. The compiler recovers one interleaved record, the common period of subsampled chroma reads, and the signed width of channel arithmetic. This exposes consecutive work to Clang without a target-specific instruction choice. The comparison includes both the source change and the compiler changes between [979bca524](https://github.com/vive-code-lang/vive/commit/979bca524987d2b02b3f207c27b55704aa9a120e) and [7d4c04a08](https://github.com/vive-code-lang/vive/commit/7d4c04a08f76d2bfdc5a3d43644addc1c563525d).

## Native time per frame

Median wall milliseconds for a 1920 × 1080 YUV420P frame. Each block used the same input frame and a random order of the two Vive workers and the reused FFmpeg 8.1.1 context. The final column gives the median of 25 paired time ratios, with a 95% bootstrap interval. Both Vive workers matched stock before timing.

| Host | Output | Before | After | Stock | After / before |
|---|---|---:|---:|---:|---:|
| Apple M5 Max | RGB0 | 5.714 | 1.839 | 0.437 | 0.313 [0.298, 0.329] |
| Apple M5 Max | RGB24 | 4.743 | 1.404 | 0.315 | 0.296 [0.286, 0.323] |
| Xeon Platinum 8573C | RGB0 | 21.108 | 4.341 | 0.680 | 0.206 [0.205, 0.206] |
| Xeon Platinum 8573C | RGB24 | 24.476 | 3.979 | 0.787 | 0.160 [0.159, 0.162] |

The M5 ran Apple Clang 21 and the AArch64 conversion policy. The Xeon ran Clang 18.1.3 and the SSSE3 policy. Both used `-O3` on the generated C. Each timed observation covered one frame on M5 or two on Xeon. Other jobs were active on the M5. Median thread CPU milliseconds fell from 5.404 to 1.839 for RGB0 and from 4.651 to 1.385 for RGB24. For the odd 641 × 361 RGB0 frame, M5's paired wall ratio was 0.974. The speedup depends on the conversion path. Stock SIMD retains a substantial lead on full frames.

## Compiler time

Each observation started a fresh `nativeC export ports/ffmpeg/swscale/planar.vive sws_planar_rgb vive_sws_planar_rgb` process with its output directed to the null device. The clock includes loading, checking, optimization and C emission. Four warm-up pairs preceded 21 measured pairs in random order. Downstream C compilation and frame execution have their own clocks.

| Host | Wall ms before → after | Process CPU ms before → after | Paired CPU ratio, median [IQR] |
|---|---:|---:|---:|
| M5 Max | 86.35 → 83.01 | 79.96 → 80.03 | 0.999 [0.984, 1.024] |
| Xeon | 121.97 → 117.51 | 137.33 → 133.54 | 0.973 [0.967, 0.983] |

One larger worker exposed a cost of the extra proof coverage. The optimizer initially cloned a loop in `vectorscope_finish` to check three addresses that were constant across its iterations. Limiting scalar preflight to unresolved, changing accesses brought the M5 `__text` section back from 6,576 to its original 3,848 bytes. Bulk transfers retain the complete footprint test before their first store.

## Correctness and replay

The public planar check exercised both conversion directions across the supported policies. Every admitted frame matched FFmpeg byte for byte.

| Host | Frames tested | Matched | Expected refusals | Unexpected mismatches |
|---|---:|---:|---:|---:|
| M5 Max | 30,240 | 30,212 | 28 | 0 |
| Xeon | 45,360 | 45,360 | 0 | 0 |

The 28 expected refusals were reverse conversions from RGB to YUV under the AArch64 policy. Stock reads outside the active image in those cases. Changing only source padding for 32 × 17 and 34 × 21 frames changed 32 visible chroma bytes in each stock output. Vive refused the conversion and preserved the destination bytes and result words. All 15,120 forward conversions on M5 and 22,680 on Xeon matched, including the RGB path measured here. [Padding experiment](https://github.com/vive-code-lang/vive/blob/7d4c04a08f76d2bfdc5a3d43644addc1c563525d/ports/ffmpeg/swscale/planar.md)

AddressSanitizer and UndefinedBehaviorSanitizer covered 144 and 216 frames respectively. The allocation probes covered 406 and 609 refusals. At the private row boundary, 4,160 M5 cases matched an independent integer model, including 2,916 failures with visible partial output. A separate set of 14,454 sampled-access cases on each host exercised clipping, wrapping indices and overlapping buffers. The checked interpreter also replayed 225 of these cases.

The focused arithmetic tests compared mixed integer/float expressions, ordered scalar and memory folds, all four rounding modes, flags, callback refusal, aliasing and partial publication against native controls. The typed-lane tests exposed a discarded square root whose exception flag Clang dropped. The [runtime fix](https://github.com/vive-code-lang/vive/commit/2703b4308) selects a constrained square root when math errno is disabled and preserves the library's domain-error behavior when enabled. Typed lanes, ordered loops, host views and arithmetic regions passed on both machines with that header.

Run the maintained [small benchmark](../../cases/ports/ffmpeg/swscale/video_swscale_planar/README.md) for the interleaved stores, and the [public harness](https://github.com/vive-code-lang/vive/blob/7d4c04a08f76d2bfdc5a3d43644addc1c563525d/ports/ffmpeg/swscale/planar.md) for the full conversion. The public timing command compares one revision with fresh and reused stock contexts. Run it for each revision and select the matching host profile.

```sh
./benchmarks/bench check 'swscale-planar-*'
./benchmarks/bench run swscale-planar-yuv420-rgb0-direct
python3 ports/ffmpeg/swscale/planar_check.py --stock-build "$stock" --sanitize --report /tmp/planar.json
python3 ports/ffmpeg/swscale/planar_bench.py --stock-build "$stock" --profile "$profile" --report /tmp/times.json --tsv /tmp/times.tsv
```
