# Packed RGB nearest resizing

The point scaler reads the luma sample and the independently selected chroma cell for each output coordinate. A half-width chroma cell covers two adjacent source pixels. RGB48BE rounds the pair before its wide matrix transform. RGB24/RGBA retain the narrow transform and RGBA's alpha rounding. The previous implementation built three filters and two full intermediate planes for these cases. The new point path allocates none. It shares its color conversion routines with the bilinear and bicubic paths.

## Correctness

The unchanged primary corpus matched all 1,183 stock frames at both compact and padded strides, including same-size copies. Another 512 stock frames covered every 24-bit RGB value and all alpha levels on the existing full-chroma point path. The targeted comparison added 30 RGB24, RGBA and RGB48BE frames across strongly reduced and odd source widths, rounding phases, the two neighboring widths at the half-chroma threshold and same-size copies. Every active output byte matched pinned FFmpeg 8.1.1. All guards survived. Generated C and its caller passed ASan/UBSan on 81 real AVFrames. The allocator accepted the selected point cases without an allocation. Refusing each of the 216 remaining allocations preserved the destination and freed all live temporary planes. Rebuilding the production command from 1e75ebeb with this revised kernel passed all 54 existing whole-file and live-pipe conditions under both optimized and sanitized builds. Its JSON matched the [PNM command receipt](../pnm/geometry_results.json) byte for byte. [General corpus](nearest-geometry.json) · [Targeted pixels](nearest-pixels.json) · [Sanitizer cases](nearest-native.json).

## Timing

Each arm uses preallocated aligned AVFrames with the same active pixels. The two checked arms use the identical immutable compiler at fc5d5d53. The original source is 3bf5b82988fe535e2b82e7c0fe15fe324634d862. Reused stock times one call to `sws_scale_frame` after initialization. Fresh stock includes context creation, setup, scaling and destruction. The Apple M5 Max was shared, with one-minute load averages of 18.14 before and 17.09 after the run. Four balanced orders rotate positions and immediate predecessors across twelve blocks. Each table entry is the median paired candidate/control elapsed time and its interquartile interval. The same benchmark verifies output against stock before and after timing. [All 36 conditions](nearest-timing.json) · [1,728 raw timed arm-blocks](nearest-timing.tsv) · [Initial three-arm cohort](geometry-timing.md).

| Format | Geometry | Candidate/original | Candidate/stock reused | Candidate/stock fresh |
| --- | --- | --- | --- | --- |
| rgba | 63×47 → 93×67 | 0.998 [0.995, 1.004] | 0.599 [0.580, 0.603] | 0.331 [0.325, 0.336] |
| rgb24 | 63×47 → 93×67 | 1.004 [0.991, 1.015] | 0.432 [0.427, 0.436] | 0.194 [0.193, 0.196] |
| rgb48be | 63×47 → 93×67 | 0.689 [0.687, 0.692] | 3.430 [3.420, 3.446] | 1.653 [1.638, 1.677] |
| rgba | 320×180 → 640×360 | 0.996 [0.991, 1.012] | 0.790 [0.757, 0.826] | 0.747 [0.708, 0.759] |
| rgb24 | 320×180 → 640×360 | 1.000 [1.000, 1.009] | 0.565 [0.560, 0.575] | 0.509 [0.500, 0.511] |
| rgb48be | 320×180 → 640×360 | 0.893 [0.887, 0.898] | 4.755 [4.751, 4.770] | 4.304 [4.262, 4.324] |
| rgba | 640×360 → 320×180 | 0.334 [0.311, 0.377] | 3.826 [3.658, 4.021] | 3.007 [2.732, 3.465] |
| rgb24 | 640×360 → 320×180 | 0.369 [0.349, 0.373] | 4.684 [4.142, 4.734] | 3.784 [3.637, 3.995] |
| rgb48be | 640×360 → 320×180 | 0.375 [0.374, 0.377] | 2.867 [2.857, 2.881] | 2.633 [2.614, 2.655] |
| rgba | 1920×1080 → 640×360 | 0.197 [0.195, 0.200] | 3.271 [3.199, 3.327] | 3.073 [2.976, 3.155] |
| rgb24 | 1920×1080 → 640×360 | 0.206 [0.201, 0.209] | 4.257 [4.075, 4.347] | 3.901 [3.832, 4.051] |
| rgb48be | 1920×1080 → 640×360 | 0.209 [0.208, 0.210] | 2.388 [2.360, 2.402] | 2.301 [2.222, 2.331] |
| rgba | 320×180 → 320×180 | 1.000 [0.979, 1.000] | 1.000 [0.909, 1.093] | 0.714 [0.667, 0.733] |
| rgb24 | 320×180 → 320×180 | 1.000 [1.000, 1.000] | 1.000 [1.000, 1.000] | 0.667 [0.659, 0.667] |
| rgb48be | 320×180 → 320×180 | 1.000 [1.000, 1.067] | 1.033 [1.000, 1.067] | 0.795 [0.780, 0.811] |

On 1920×1080 → 640×360, RGBA took 1.871 ms versus 9.475 ms for the original implementation. In that same condition stock took 0.57 ms with a reused context. RGB24 and RGB48BE also took approximately one fifth of their original time. On RGBA 320×180 → 640×360, where nearest uses the existing full-chroma copy path, bilinear and bicubic took 1.042× [1.031, 1.050] and 1.024× [1.016, 1.031] their original times after the shared color conversion changed. On the 1080p reduction these filtered ratios were 0.994× and 0.999×. Same-size gray, RGBA, RGB24 and RGB48BE all had median 1.000× versus the original. The filtered gray implementation was unchanged and its timing variation is visible in the controls.

## Replay

From the repository root, use the pinned compiler and stock build recorded in the JSON. The scripts also accept explicit `--native-c` and `--stock` or `--stock-build` paths.

```sh
python3 ports/ffmpeg/swscale/geometry_check.py --exhaustive-point --report /tmp/nearest-geometry.json
python3 ports/ffmpeg/swscale/nearest_check.py --report /tmp/nearest-pixels.json
python3 ports/ffmpeg/swscale/geometry_native.py --report /tmp/nearest-native.json
python3 ports/ffmpeg/swscale/geometry_bench.py --compare 3bf5b82988fe535e2b82e7c0fe15fe324634d862 \
  --report /tmp/nearest-timing.json --tsv /tmp/nearest-timing.tsv
```

The nearest-pixel checker requires `--report` and accepts `--stock` as a path to the reference FFmpeg executable. Use `--native-c` when testing a compiler other than the checkout’s default.
