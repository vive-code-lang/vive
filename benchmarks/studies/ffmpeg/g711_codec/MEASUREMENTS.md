# Registered G.711 AVCodec measurements

Each fresh cell reports median candidate time divided by its matched stock time for seeds 711 and 20261102, in that order. A ratio of 1.000 means equal elapsed time. Each seed ran the original 16 balanced blocks and 16 timed passes through the 327,680-sample corpus. Each cell has 16 admitted pairs. The clock includes the registered codec and its output packet or frame handling inside the AVCodec loop. [Original caller and protocol](README.md)

## Apple M5 Max

The fresh runs used the original three linked residents on macOS 26.7.2. Their stock residents were byte-identical and the original three corpora matched the independently generated inputs byte-for-byte. The first column of ratios reconstructs the three published cohorts from macOS 26.7.1. [Fresh paired samples, throughput and quartiles](evidence/m5-avcodec.json.gz) · [Original measurements](https://github.com/vive-code-lang/vive/blob/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/results/README.md)

| Operation and packet samples | Original arithmetic / tables / map | Arithmetic | Lookup tables | Historical map |
|---|---:|---:|---:|---:|
| Encode μ-law, 160 | 2.383 / 1.330 / 0.980 | 2.334 / 2.352 | 1.281 / 1.372 | 1.010 / 1.018 |
| Encode A-law, 160 | 2.477 / 1.328 / 0.971 | 2.335 / 2.428 | 1.255 / 1.300 | 0.975 / 1.003 |
| Decode μ-law, 160 | 1.267 / 1.123 / 0.978 | 1.298 / 1.338 | 1.101 / 1.178 | 1.052 / 1.005 |
| Decode A-law, 160 | 1.365 / 1.114 / 0.968 | 1.387 / 1.447 | 1.125 / 1.141 | 0.995 / 1.067 |
| Encode μ-law, 4,096 | 7.387 / 2.315 / 0.989 | 7.520 / 7.449 | 1.949 / 2.306 | 0.986 / 1.000 |
| Encode A-law, 4,096 | 7.464 / 2.300 / 0.992 | 7.450 / 7.457 | 1.981 / 2.303 | 0.997 / 0.990 |
| Decode μ-law, 4,096 | 2.728 / 1.261 / 1.000 | 2.712 / 2.702 | 1.073 / 1.290 | 0.993 / 1.005 |
| Decode A-law, 4,096 | 3.151 / 1.272 / 1.017 | 3.161 / 3.142 | 1.086 / 1.275 | 1.006 / 0.994 |

For 4,096-sample μ-law encoding, stock throughput in the table cohort rose from 3.070 to 4.535 billion samples/s across the two seeds. The candidate rose from 1.618 to 1.974 billion samples/s. The table retains each paired result. The eight separate one-second μ-law profiles collected 767–775 main-thread samples per process. The top frame was FFmpeg's PCM worker for stock and the issued worker for each arithmetic or table candidate. [Raw profile counts and symbols](evidence/m5-pc-samples.json.gz)

## Intel Xeon Platinum 8573C

Ubuntu Clang 18.1.3 linked FFmpeg 8.1.1 and one common stock resident. All four source revisions contain the same timing driver, FFmpeg integration patch and adapter headers. Each accepted pair ran on CPU 92 while its physical sibling 93 recorded zero busy jiffies. The three historical issuers reproduced all 12 original generated C units byte-for-byte. The fourth issuer at `fc13a806` compiled the unchanged map source through its ordinary checked body. Twenty debugger observations reached the expected worker through the registered send/receive API across all five products, both laws and both directions. [Linux pairs, dispatch and product extents](evidence/linux-avcodec.json.gz) · [Compiler and port revisions](source.json)

| Operation and packet samples | Arithmetic | Lookup tables | Historical map | First corrected map |
|---|---:|---:|---:|---:|
| Encode μ-law, 160 | 3.291 / 3.279 | 1.369 / 1.331 | 1.020 / 1.021 | 1.397 / 1.392 |
| Encode A-law, 160 | 3.489 / 3.476 | 1.354 / 1.360 | 1.040 / 1.038 | 1.315 / 1.300 |
| Decode μ-law, 160 | 1.825 / 1.827 | 1.390 / 1.413 | 1.065 / 1.070 | 1.408 / 1.400 |
| Decode A-law, 160 | 1.910 / 1.902 | 1.427 / 1.432 | 1.009 / 0.999 | 1.321 / 1.334 |
| Encode μ-law, 4,096 | 11.552 / 11.622 | 2.484 / 2.591 | 1.028 / 1.023 | 2.698 / 2.689 |
| Encode A-law, 4,096 | 12.142 / 12.144 | 2.446 / 2.390 | 1.046 / 1.020 | 2.261 / 2.327 |
| Decode μ-law, 4,096 | 5.985 / 6.006 | 3.349 / 3.322 | 1.232 / 1.253 | 3.266 / 3.261 |
| Decode A-law, 4,096 | 6.426 / 6.447 | 3.542 / 3.523 | 0.962 / 0.975 | 3.032 / 3.013 |

The μ-law and A-law decode exports have identical object `.text` before linking within each mapped treatment. The historical objects contain 411 bytes each in that section and the corrected objects contain 400 each. The laws use different lookup tables and link at distinct addresses in the same resident. The paired results include the registered caller and each linked worker. [Object sections and linked symbol addresses](evidence/linux-avcodec.json.gz)

## Time inside the registered API

The clock totals below sum both arms across the 128 admitted pairs per treatment and seed. Each timed child in these full schedules processed 5,242,880 samples. The M5 runs recorded 1,536 timed children. Linux admitted 2,048 timed children and retained 0 excluded pairs with their measurements and sibling counters. The bounded default keeps two blocks and one timed pass for all eight cells. Every invocation first checked 2,621,440 samples and 3,932,160 output bytes per actor against the independent wire and signed-sample expectations. A second empty FFmpeg build directory reproduced the arithmetic SDK using the independently built original issuer and passed all eight output checks. [M5 observations](evidence/m5-avcodec.json.gz) · [Linux observations](evidence/linux-avcodec.json.gz)

| Host and treatment | Timed AVCodec seconds, 711 / 20261102 | Excluded pairs, 711 / 20261102 |
|---|---:|---:|
| M5 Max, Arithmetic | 1.715 / 1.607 | 0 / 0 |
| M5 Max, Lookup tables | 1.300 / 1.039 | 0 / 0 |
| M5 Max, Historical map | 0.942 / 0.926 | 0 / 0 |
| Xeon 8573C, Arithmetic | 3.024 / 2.999 | 0 / 0 |
| Xeon 8573C, Lookup tables | 1.702 / 1.687 | 0 / 0 |
| Xeon 8573C, Historical map | 1.341 / 1.325 | 0 / 0 |
| Xeon 8573C, First corrected map | 1.745 / 1.660 | 0 / 0 |
