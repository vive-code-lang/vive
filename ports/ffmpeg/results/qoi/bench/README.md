# QOI callback timing

On this Apple M5 Max, checked Vive encoded the repeating RGBA frame in about half the time of stock FFmpeg. For the 512×384 photograph, the first run’s median paired Vive/stock ratios were 0.966 for encoding and 1.017 for decoding. Repeating the schedule gave 0.985 and 1.009, respectively. Both codecs produced identical QOI packets and decoded every source pixel for all four inputs. [Repeat samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/qoi/bench/replay/timings.tsv) · [Repeat summary](replay/summary.tsv)

| RGBA input | Size | Encode, stock / Vive (ms) | Vive / stock | Decode, stock / Vive (ms) | Vive / stock |
| --- | --- | ---: | ---: | ---: | ---: |
| Noisy photograph | 128×96 | 0.0794 / 0.0606 | 0.769 | 0.0422 / 0.0422 | 0.991 |
| Noisy photograph | 512×384 | 1.3332 / 1.2959 | 0.966 | 0.7772 / 0.7884 | 1.017 |
| Repeating RGBA | 128×96 | 0.0296 / 0.0142 | 0.492 | 0.0245 / 0.0148 | 0.600 |
| Repeating RGBA | 512×384 | 0.4662 / 0.2204 | 0.481 | 0.3892 / 0.2887 | 0.739 |

The [192 samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/qoi/bench/timings.tsv) are twelve adjacent stock/Vive pairs for each input, size and direction. Each codec ran first six times per case. The times above are median milliseconds per frame. The ratios are medians of the paired elapsed-time ratios. [Summary](summary.tsv) includes the third and tenth ordered ratio of twelve. [Host and build details](metadata.json) record the compiler, clock, flags and frame counts.

The measured Vive codec source is `f9ead3d9eabb7d1f815b779ac8ba84b7eef3a6ca`. The photograph is FFmpeg 8.1.1’s `tests/reference.pnm` bilinearly resampled with fixed-seed, ±3 common-channel noise and opaque alpha. The repeating frame uses four RGBA colors, including one translucent color, in 48×9 pixel tiles. Compressed packets measured 29,542 and 358,439 bytes for the photograph, and 610 and 8,482 bytes for the repeating pattern, at the small and large sizes respectively.

The [driver](../../../upstream/qoi_timing.h) links directly to each build’s registered libavcodec. Each sample opens a single-threaded context and compares one full output to the stock compressed packet or source RGBA before the clock. It then warms up three more frames and times codec send/receive plus output packet/frame release. Both sizes process 6,291,456 pixels per sample. Input construction, file I/O, context initialization, and byte comparison occur outside the clock. The machine used normal macOS scheduling. Each sample reused its input frame, so these are warm single-frame workloads on one host.

Build both binaries using the [QOI integration instructions](../../../upstream/QOI.md). Run from the repository root to generate fresh results in the ignored research cache.

```sh
python3 ports/ffmpeg/upstream/qoi_timing.py --out .research-cache/ffmpeg/qoi-timing
```

On a separate [pinned Linux x86-64 run](linux-x86_64/README.md), the same large photograph encoded in 1.085× stock time and decoded in 0.619× stock time. The Linux measurements use the combined-codec build and have their own raw samples.
