# Four-sample H.264 luma filtering

The 8-bit H.264 quarter-pixel predictor processes four adjacent samples per checked word. Horizontal and vertical half-pixel filters use coefficients `[1, -5, 20, 20, -5, 1]`. Diagonal prediction retains the signed, unrounded horizontal sums for the vertical pass. Higher bit depths use the existing scalar path. FFmpeg selects the reference picture and source region. The destination writer consumes the prediction after the source borrow ends.

On the R17 release, swapping only the predictor archive reproduced all 681,160,704 decoded bytes across 226 streams. The previous and four-sample decoders both differed from stock at the same 6,388 bytes in `tail-shift-temporal-high.h264`, a known IDCT difference. All four builds passed the same three upstream H.264 FATE references. Changing only the half-pixel bias or diagonal shift changed decoded output on the three conformance streams below.

In a separate build with only the Vive luma predictor enabled, all 226 streams matched stock FFmpeg byte for byte. The same predictor objects linked into the full R17 decoder also reproduced its archived outputs. The maintained suite exercised 87,591 registered callbacks on 28 streams. GCC 13 and Clang 18 sanitizer guards each passed 3,840 comparisons against the original portable callbacks and four short-view refusals.

Each entry is median process CPU time in milliseconds on the recovered R17 release. The four executables ran in all 24 orders per stream. The native-luma column uses stock luma with the other checked providers installed. The timing source was `282e2e0c1065006d57441fb30d8cfd83a17f9f01`.

| Upstream conformance stream | Stock FFmpeg | Native luma | Earlier Vive | Four-sample Vive |
| --- | ---: | ---: | ---: | ---: |
| Toshiba CAVLC | 88.36 | 273.53 | 342.96 | 306.32 |
| Toshiba CABAC | 189.83 | 314.53 | 383.61 | 346.74 |
| MBAFF | 109.20 | 214.07 | 319.48 | 259.37 |

The four-sample version used less time than the previous checked predictor in all 90 fractional 8-bit callback cases. The median paired ratio was 0.436. On the 10-bit callback cohort the median ratio was 1.013, and the 18 vertical cases took 1.148 times the previous implementation's time. These ratios describe the original R17 products. The later private-word declarations were checked for conformance separately.

The callback and full-decoder benchmark accepts paths to the original stock build, checked archives or executables, physical CPU and SMT sibling, and output directory. It records every admitted and rejected group. Run `python3 fractional_bench.py --help` for the arguments of the `kernel` and `decode` modes.

