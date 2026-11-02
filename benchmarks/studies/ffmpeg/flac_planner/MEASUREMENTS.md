# Registered FLAC planner measurements

The selected stereo-interval planner reduced registered encoder time against the original checked source on every input and both hosts. Its comparison with stock FFmpeg depended on the host. At 4,096 samples, it took 0.970–0.973× stock for mono and 1.046–1.049× for stereo on M5. On the Xeon, the corresponding ratios were 1.921–1.924× and 1.790–1.791×.

Each entry below is a median of 16 paired in-child wall-time ratios for the indicated frame shape. The original column uses the saved M5 schedule. Each pair of fresh values uses seeds 20261026 and 20261102 in that order. The M5 runs used the four original linked programs. Linux rebuilt both FFmpeg SDKs, the issuer and the four registered clients from the public revisions.

| PCM16 frame | Original M5 selected / stock | Fresh M5 selected / stock | Fresh M5 selected / original | Xeon selected / stock | Xeon selected / original |
|---|---:|---:|---:|---:|---:|
| Mono, 256 | 0.825 | 0.832 / 0.842 | 0.932 / 0.936 | 1.209 / 1.193 | 0.915 / 0.919 |
| Stereo, 256 | 0.941 | 0.949 / 0.951 | 0.890 / 0.885 | 1.365 / 1.367 | 0.886 / 0.877 |
| Mono, 4,096 | 0.980 | 0.970 / 0.973 | 0.929 / 0.922 | 1.921 / 1.924 | 0.919 / 0.918 |
| Stereo, 4,096 | 1.043 | 1.046 / 1.049 | 0.886 / 0.889 | 1.791 / 1.790 | 0.878 / 0.879 |

Both hosts reproduced the original payload byte and CRC-footer totals for every interval, including stock. Each host qualified all four complete stream roles and all 4,677 original/selected capacity comparisons before each schedule. The fresh M5 process-cycle ratios for 4,096-sample stereo were 1.040× and 1.041× stock. The original reported 1.037×. The Linux wall runs pinned CPU 92 on an Intel Xeon Platinum 8573C. Its SMT sibling 93 accumulated zero busy ticks in either complete schedule. The Linux quick command, including stream and capacity validation, finished in 0.993 s. [Complete M5 and quick intervals](evidence/m5-avcodec.json.gz) · [Complete Xeon and quick intervals](evidence/linux-avcodec.json.gz) · [Original table](https://github.com/vive-code-lang/vive/blob/af16365297bd40a10cc24cfee380168a0bf027d6/ports/ffmpeg/results/flac-encode/planner.md)

The Linux Clang 18 clients reached the real FFmpeg encoder through `avcodec_send_frame`. All three checked stacks also reached `vive_flac_encode_frame`. The Linux issuer reproduced the original portable generated C exactly for the original, left-only and stereo-interval exports, at 46,374, 46,955 and 48,330 bytes. The original M5 clients used Apple Clang 21.0.0 build 2100.3.34.2. The fresh Mac qualification helper used build 2100.4.1.1. Attributing the host difference to a particular checked stage or the stock SIMD dispatch would require a narrower measurement. The separate eight-texture encoder and LPC study tracks that investigation. [Source and dispatch checks](evidence/qualification.json) · [Registered FLAC performance issue](https://github.com/vive-code-lang/vive/issues/167)

The complete M5 FFmpeg tools from the earlier upstream build occupied 1,784,840 bytes for stock and 1,784,920 for checked. Fresh filesystem observations of those retained Mach-O programs reproduced both figures. The four resident clients have their own executable sizes in the timing records. [Original complete-program footprint](https://github.com/vive-code-lang/vive/blob/f32bd666d/ports/ffmpeg/results/flac-encode/upstream.json) · [Independent footprint observation](evidence/qualification.json)
