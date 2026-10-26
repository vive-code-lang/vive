# Checked grayscale horizontal filtering

The 1080p gray bicubic downscale now takes 0.744× the original checked time [0.710, 0.788]. It still takes 11.455× stock with a reused context and 8.184× stock with a fresh context on this Apple M5 Max. The original and selected calls measured 6.886 ms and 5.207 ms at the median. Ratios are paired by block, so they can differ from ratios of these two independent medians.

## Where the original spends time

On published geometry source `3bf5b829`, the median 1920×1080 → 640×360 bicubic horizontal pass took 4.517 ms, the vertical pass 1.197 ms, and the two filter tables plus intermediate allocation 0.102 ms. The same process measured 5.541 ms for the uninstrumented call. Each output matched stock. The observer inserts clock reads around the five outer calls in the pinned generated C, retains the original uninstrumented entry, and checks every output. Per-stage medians need not sum to the median of the whole call. [Original stage samples](original-stages.json).

The selected path is ordinary Vive source. For 8-bit gray and a horizontal shrink, it first checks whether all coefficients fit signed 16 bits and the support comprises complete groups of four source pixels. It repacks these groups in the existing private horizontal filter buffer. Each packed load then supplies four coefficients and one checked 32-bit byte-view read supplies the corresponding four samples. Products and sums retain their original word precision. Other supports, upscales and pixel formats use the original filter. The package makes no new native allocation. [Implementation](../gray_resize.vive).

## Selecting the source

The initial experiment allowed four-sample loads on both upscales and downscales. It compared full-width coefficients, packed coefficients, and the checked implementation at `ba46fd75d97413d493062d2fd1f278a140b738b3`. Each pair ran independently with the two stock controls. For 1080p bicubic, packed/original took 0.750× [0.724, 0.770], full-width/original took 0.881× [0.865, 0.886], and full-width/packed took 1.178× [1.160, 1.191] in their respective paired blocks. For 320×180 → 640×360 bilinear, the packed version took 1.052× [1.044, 1.063] the original time. That observation prompted the horizontal shrink guard. [Initial statistics](initial-timing.json) · [Initial raw samples](initial-timing.tsv).

The final trial used that exact guarded source. All four upscaling intervals contain parity and the median for same-size copies was 1.000×. Each arm starts with an already allocated, aligned AVFrame. The reused stock arm times `sws_scale_frame`; fresh stock creates, configures, uses and frees a context each call. Both checked arms include all table setup, intermediate allocation and filtering. Each measurement pair has twelve blocks, with the four balanced arm orders repeated three times. Data and stock-oracle seeds are the same within and across cohorts. FFmpeg is pinned at 8.1.1 (`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`), and the checked compiler is `fc5d5d5307b5efda65744ae73528238c06740a34`. The M5 Max was a shared host. The final one-minute load average changed from 11.46 to 11.66; the initial trial changed from 22.07 to 20.42. The comparisons below are within the final cohort. [Final statistics](final-timing.json) · [Final raw samples](final-timing.tsv).

| Format and filter | Geometry | Selected/original | Selected/stock reused | Selected/stock fresh |
| --- | --- | --- | --- | --- |
| gray bilinear | 63×47 → 93×67 | 1.073 [0.943, 1.160] | 9.795 [9.228, 10.707] | 2.343 [2.160, 2.706] |
| gray bicubic | 63×47 → 93×67 | 1.023 [0.972, 1.072] | 9.665 [8.945, 11.498] | 2.313 [2.137, 2.427] |
| gray bilinear | 320×180 → 640×360 | 0.918 [0.882, 1.227] | 15.879 [14.415, 20.443] | 8.548 [7.560, 10.839] |
| gray bicubic | 320×180 → 640×360 | 1.006 [0.946, 1.040] | 18.410 [15.923, 20.085] | 7.882 [6.008, 9.598] |
| gray bilinear | 640×360 → 320×180 | 0.779 [0.713, 0.840] | 11.403 [10.690, 12.176] | 7.325 [6.501, 7.737] |
| gray bicubic | 640×360 → 320×180 | 0.757 [0.683, 0.841] | 13.505 [11.998, 15.303] | 6.023 [4.758, 6.751] |
| gray bilinear | 1920×1080 → 640×360 | 0.825 [0.770, 0.844] | 11.360 [10.341, 11.628] | 8.623 [8.120, 9.011] |
| gray bicubic | 1920×1080 → 640×360 | 0.744 [0.710, 0.788] | 11.455 [10.346, 12.250] | 8.184 [7.610, 9.136] |
| gray bicubic | 320×180 → 320×180 | 1.000 [0.917, 1.000] | 1.000 [0.667, 1.000] | 0.286 [0.250, 0.286] |
| gray neighbor | 1920×1080 → 640×360 | 1.000 [0.857, 1.027] | 1.538 [1.472, 1.772] | 1.205 [1.074, 1.301] |
| rgba bicubic | 1920×1080 → 640×360 | 0.970 [0.928, 1.011] | 4.498 [4.370, 4.610] | 4.495 [4.348, 4.713] |

## Correctness and replay

The selected source matched 1,183 stock geometry frames both at tight and padded strides (2,366 outputs), and the 512 earlier full-color nearest controls. All 81 ASan/UBSan AVFrame cases, including the 216 injected allocation refusals, reproduced the existing native receipt. The selected pixel and sanitizer JSON files were byte-identical to the existing receipts. The optimized and sanitized production commands rebuilt from the 1e75ebeb host passed all 54 file/pipe cases each, and returned the same [PNM command receipt](../../pnm/geometry_results.json). Its test harness pumps stdin while independently draining stdout, including legitimate early frame-limit exits. A 1,171-byte PGM fixture reproduced the old synchronous pipe stall twice and returned identical 1,056-byte outputs on eight runs apiece with stock, the published nearest command, and both selected builds. [Pixel corpus](../nearest-geometry.json) · [Native failures](../nearest-native.json).

The two patches reconstruct the research controls from the selected source. The all-scales patch removes one guard. The full-width patch uses a checked 32-bit sample load and the original 64-bit coefficient cells, without a coefficient repack. The benchmark obtains all other model files from the immutable baseline. No generated C, machine code or decoded media is required in Git.

```sh
python3 ports/ffmpeg/swscale/gray-horizontal/profile.py --report /tmp/gray-stages.json
python3 ports/ffmpeg/swscale/gray-horizontal/compare.py --initial --report /tmp/gray-initial.json --tsv /tmp/gray-initial.tsv
python3 ports/ffmpeg/swscale/gray-horizontal/compare.py --report /tmp/gray-final.json --tsv /tmp/gray-final.tsv
python3 ports/ffmpeg/swscale/geometry_check.py --exhaustive-point --report /tmp/gray-pixels.json
python3 ports/ffmpeg/swscale/geometry_native.py --report /tmp/gray-native.json
```
