# QOI on Linux x86-64

On the Intel Xeon Platinum 8573C, checked Vive decoded the 512×384 noisy photograph in 0.619× stock FFmpeg’s elapsed time. Encoding the same photograph took 1.085× stock time. The repeating frame was faster in Vive in both directions at both sizes.

| RGBA input | Size | Encode, stock / Vive (ms) | Vive / stock | Decode, stock / Vive (ms) | Vive / stock |
| --- | --- | ---: | ---: | ---: | ---: |
| Noisy photograph | 128×96 | 0.1469 / 0.1482 | 0.993 | 0.1828 / 0.1081 | 0.568 |
| Noisy photograph | 512×384 | 2.5477 / 2.6972 | 1.085 | 2.8597 / 1.8108 | 0.619 |
| Repeating RGBA | 128×96 | 0.0466 / 0.0349 | 0.732 | 0.0439 / 0.0201 | 0.449 |
| Repeating RGBA | 512×384 | 0.7238 / 0.5467 | 0.751 | 0.7136 / 0.3282 | 0.446 |

This run uses the [same in-process driver, inputs and sample sizes](../README.md) as the Mac run. It compares a fresh, unmodified FFmpeg 8.1.1 build with the [simultaneous Vive G.711/QOI build](../../../../upstream/COMBINED.md). The driver uses only the registered QOI codec. Both binaries used Ubuntu Clang 18.1.3 and ran pinned to logical CPU 54. The two encoders produced identical compressed packets for all inputs. Each decoder reproduced every byte of the original RGBA input. [Host details](metadata.json) · [192 raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/qoi/bench/linux-x86_64/timings.tsv) · [Paired summary](summary.tsv)

A second 192-sample run on the same CPU put the large photograph at 1.103× stock encode time and 0.615× stock decode time. Repeating the 512×384 palette frame gave 0.753× for encode and 0.461× for decode. [Repeat samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/qoi/bench/linux-x86_64/replay/timings.tsv) · [Repeat summary](replay/summary.tsv)
