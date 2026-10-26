# Public geometry call timing

The checked image source at `3bf5b82988fe535e2b82e7c0fe15fe324634d862`
and stock FFmpeg 8.1.1 converted the same packed gray or RGBA AVFrames on one
shared Apple M5 Max. One stock control reused its configured context across
frames. The other created, used and freed a context inside each measured call.
Vive's stateless entry includes every temporary allocation, filter construction
and pixel write. Input and output AVFrames were allocated in advance for all
three arms. Each output matched the independently generated FFmpeg CLI
reference before and after timing. The native compiler was
`fc5d5d5307b5efda65744ae73528238c06740a34`, with Apple Clang 21 at
`-O3`. [Runner](geometry_bench.py) · [Caller](geometry_native.c)

Each row gives median elapsed milliseconds for Vive and the median paired
Vive/stock time ratio with its interquartile range. Twelve blocks per row
used all six arm orders twice. Ratios below one indicate less time in Vive.
The 1-minute host load was 11.63 at the beginning and end of the run. Other
desktop and correctness processes were present. [Raw observations](geometry-timing.tsv) · [Results](geometry-timing.json)

| Geometry | Format and filter | Vive ms | Vive / reused stock | Vive / fresh stock |
| --- | --- | ---: | ---: | ---: |
| 63×47 → 93×67 | gray neighbor | 0.003 | 1.13 [1.13, 1.14] | 0.37 [0.36, 0.37] |
| 63×47 → 93×67 | gray bilinear | 0.024 | 8.94 [8.52, 9.23] | 2.42 [2.32, 2.46] |
| 63×47 → 93×67 | gray bicubic | 0.030 | 10.83 [10.66, 10.99] | 2.46 [2.43, 2.49] |
| 63×47 → 93×67 | rgba neighbor | 0.006 | 0.58 [0.57, 0.59] | 0.32 [0.32, 0.33] |
| 63×47 → 93×67 | rgba bilinear | 0.082 | 6.78 [6.71, 6.83] | 3.78 [3.75, 3.85] |
| 63×47 → 93×67 | rgba bicubic | 0.106 | 2.88 [2.77, 2.89] | 2.13 [2.13, 2.15] |
| 320×180 → 640×360 | gray neighbor | 0.105 | 2.92 [2.90, 3.00] | 1.98 [1.94, 1.98] |
| 320×180 → 640×360 | gray bilinear | 0.586 | 14.58 [14.26, 14.68] | 8.60 [7.98, 8.80] |
| 320×180 → 640×360 | gray bicubic | 0.767 | 16.37 [16.32, 16.61] | 8.23 [8.01, 8.45] |
| 320×180 → 640×360 | rgba neighbor | 0.223 | 0.82 [0.82, 0.82] | 0.76 [0.75, 0.76] |
| 320×180 → 640×360 | rgba bilinear | 2.140 | 6.44 [6.41, 6.61] | 5.90 [5.85, 5.94] |
| 320×180 → 640×360 | rgba bicubic | 2.883 | 2.33 [2.24, 2.34] | 2.24 [2.17, 2.25] |
| 640×360 → 320×180 | gray neighbor | 0.027 | 1.59 [1.57, 1.65] | 0.96 [0.96, 1.00] |
| 640×360 → 320×180 | gray bilinear | 0.433 | 13.87 [13.56, 13.94] | 8.47 [8.24, 8.49] |
| 640×360 → 320×180 | gray bicubic | 0.850 | 16.44 [15.70, 19.23] | 8.42 [7.32, 10.45] |
| 640×360 → 320×180 | rgba neighbor | 1.370 | 10.59 [10.48, 10.74] | 9.41 [9.26, 9.55] |
| 640×360 → 320×180 | rgba bilinear | 2.019 | 4.16 [4.09, 4.26] | 3.90 [3.84, 4.07] |
| 640×360 → 320×180 | rgba bicubic | 2.575 | 3.68 [3.63, 3.79] | 3.45 [3.41, 3.50] |
| 1920×1080 → 640×360 | gray neighbor | 0.106 | 1.68 [1.62, 1.70] | 1.28 [1.25, 1.29] |
| 1920×1080 → 640×360 | gray bilinear | 3.479 | 12.98 [12.54, 13.51] | 10.53 [10.19, 10.82] |
| 1920×1080 → 640×360 | gray bicubic | 5.404 | 13.92 [13.54, 14.32] | 10.25 [10.00, 10.54] |
| 1920×1080 → 640×360 | rgba neighbor | 9.790 | 16.35 [15.72, 16.97] | 15.68 [15.03, 16.18] |
| 1920×1080 → 640×360 | rgba bilinear | 16.255 | 5.39 [5.28, 5.47] | 5.30 [5.20, 5.39] |
| 1920×1080 → 640×360 | rgba bicubic | 22.017 | 4.49 [4.38, 4.68] | 4.38 [4.34, 4.47] |

At 1920×1080→640×360, RGBA point scaling uses stock's paired input chroma.
The checked source uses its general resampling pass to build the intermediate
image even though each destination selects only one luma and one chroma
position. Full-chroma point upscaling uses a direct checked source walk. The
gray bicubic path likewise rebuilds both axes and its entire horizontal
working plane for each public call. These costs are included in the reported
ratios.

```sh
python3 ports/ffmpeg/swscale/geometry_bench.py --report geometry-timing.json --tsv geometry-timing.tsv
```
