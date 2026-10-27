# Quarter-pixel decoding on Linux x86-64

The selected Vive implementation copies or averages 4- and 8-byte chunks. When a sample falls on an integer pixel it can fill the packed prediction rows directly. Fractional positions still run the six-tap interpolation. The AVFrame source borrow ends before the destination write begins in both cases. Bitwise averaging masks off carries between neighboring 8- or 16-bit samples.

The comparison uses the same native libavcodec client for stock FFmpeg 8.1.1, the scalar Vive implementation from `870fa66cc2fb922484a8ac1d63790aab59857583`, and the packed implementation. Clang 18.1.3 compiled all three. Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` emitted both Vive versions. The changed checked source reproduced all 530 frames, every observed callback count, the sanitizer comparison, the independent predicted samples and the diagonal mutation in the existing Linux result. [Functional record](x86_64.json)

Each trial decodes preloaded packets, drains the decoder and compares its returned frame count and sample value across all three arms. Twelve matched triples per stream include every arm order twice. The table gives medians of elapsed-time ratios. A ratio below 1 means the numerator finished faster. [All 72 triples, arm order, repeats and interquartile ranges](timings.json) · [Native client](../h264_idct_bench.c)

| Stream | Scalar / stock | Packed / stock | Packed / scalar |
| --- | ---: | ---: | ---: |
| Baseline 8-bit | 2.129 | 1.205 | 0.566 |
| High 8-bit | 2.314 | 1.250 | 0.540 |
| High 10 | 1.681 | 1.160 | 0.691 |
| All phases, 8-bit 4:2:0 | 2.964 | 2.811 | 0.953 |
| All phases, 14-bit 4:2:0 | 1.720 | 1.644 | 0.954 |
| Complementary fields, 10-bit 4:2:2 | 1.607 | 1.114 | 0.693 |

Integer motion represented 89–90% of callbacks on the three ordinary progressive streams and 6.1% on the generated all-phase streams. The latter exercise the remaining scalar interpolation cost. All 216 measured and 12 pilot processes ran with affinity restricted to logical CPU 46 on a shared Xeon Platinum 8573C. Its sibling, CPU 47, spent 99.57% of measured host ticks idle across the enclosing driver interval. This is one native Linux cohort.

Use the [matched decoder harness](../h264_mc_chroma/bench.py) with `--stock`, `--previous` (the scalar build) and `--vive` (the packed build). The retained run used `--pairs 12 --target-ms 90 --cpu 46 --cases baseline high high10 phases-yuv420p phases-yuv420p14le complementary-yuv422p10le`.
