# Re-encoding MPEG-4 with a checked horizontal flip

Vive decoded MPEG-4 B pictures from Matroska, reversed each visible Y, U and V row, then encoded a new MPEG-4 stream. Vive owns packet selection, the two codec loops, frame transfer, refusal, draining and trailer handling. FFmpeg supplies the MPEG-4 codecs, container and native frame allocation. The measured release was `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7`, built with `--parallel-recode`. [Command and implementation](../../../recode/README.md#horizontal-flip)

| Input | Pictures | M5 Max Vive/stock wall [95% CI] | Xeon 8573C, two physical cores, Vive/stock wall [IQR] |
|---|---:|---:|---:|
| 48×32 | 9 | 1.024 [0.945, 1.135] | 0.818 [0.802, 0.831] |
| 320×192 | 96 | 1.038 [1.032, 1.068] | 0.949 [0.876, 0.973] |
| 640×360 | 72 | 1.041 [1.027, 1.054] | 0.990 [0.958, 1.013] |

A ratio below one means Vive finished sooner. Each estimate is the median of 24 paired full-command timings, with 12 pairs in each launch order per input and 144 fresh processes per host. Timing includes startup, decoding, filtering, encoding, I/O and process exit. The M5 short clip was sensitive to launch order. The Linux intervals show the middle half of observations. [M5 raw data and method](9e5bd7e/macos/README.md) · [Linux raw data and method](9e5bd7e/linux/README.md) · [Earlier unfiltered command](../parallel/README.md)

Before timing, each host decoded the three inputs to raw YUV, reversed their rows independently of FFmpeg, and checked the filtered streams against stock. Across natural and capped acceptance cases, each profile also reproduced all 90 decoded pictures, their packet payloads and clocks on its own host. One forced allocation failure on the fourth picture preserved the pixels and native buffer references held by the decoder, which went on to decode 25 more pictures. On the Mac a second probe shortened a chroma row after 65 successful writes into the fresh output. The checked row refused the short span, preserved the original frame and allowed a successful retry. [Mac media and failure tests](9e5bd7e/macos/functional.md) · [Partial-row probe](partial-row/) · [Linux native and media results](9e5bd7e/linux/functional-review.json)

The shipped filter reused the existing 159-token checked row. Its five production C files grew by 740 net `o200k_base` tokens, including diagnostics. A separate 371-token checked plane walker demonstrates which work can move out of the native adapter. It checks bounds, row order and disjoint spans before it writes. Native code must still establish the storage extent and keep the decoder and destination buffers alive during the borrow. The walker passed padded rows, seven refusal cases and five compile-negative cases. The whole-command timings above use the shipped row adapter. [Source accounting](source-cost/) · [Plane walker and replay](plane-views/) · [Mac build provenance](9e5bd7e/macos/builds.md)
