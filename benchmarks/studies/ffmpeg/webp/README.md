# Registered WebP lossless throughput

These three studies run FFmpeg 8.1.1's public WebP AVCodec on the original RIFF packets. Each checked client uses the archived WebP substitution, its own checked entropy and transform graph, and FFmpeg's frame allocator. The driver compares every active ARGB byte with an independent stock rawvideo invocation before timing. Each timed process preloads one packet, warms nine frames, and records wall and process CPU nanoseconds around packet send/receive, decoding, publication and frame release. [Registered client](client.c) · [Shared registration sources](../sources/vp8.patch)

| Study | Compared implementations | Inputs |
| --- | --- | --- |
| `webp-lossless-transform-throughput` | Stock and the initial checked decoder at `ea763d64` | The original 12×8 and 128×128 throughput packets, dual-transform FATE, six transform orders and eight indexed-color cases |
| `webp-lossless-prefix-throughput` | Stock, the initial canonical walk and the `71cd8db6` nine-bit prefix table | The two FATE packets, the 2048×396 Google packet and the original controlled 32×24 lengths-1–15 packet |
| `webp-lossless-predictor-throughput` | Stock, `b93c4e5c`, row/neighbor reuse alone, packed gradient alone and selected `9cf49c03` | All 14 controlled predictor modes and the three original FATE/Google throughput packets |

A separate predictor client runs the archived mode observer without starting a clock. It checks the complete Lena and Google histograms against the retained profile, including the number of pixels using modes 12 and 13. The ordinary timed clients use the uninstrumented objects. [Predictor arms and observer](sources/README.md) · [Retained histograms](sources/predictor-modes.json)

## Run

`./benchmarks/bench study webp-lossless-prefix-throughput` runs one bounded rotation. Add `--blocks 0` for full-output and refusal checks only, or `--skip-large` for a quick run on the smaller packets. The report includes the actual input dimensions, bytes, source revisions, role order, calls and elapsed nanoseconds. The historical Linux cohorts used their recorded builds, pinned CPU and larger repetition counts.

For all three studies, prepare the seven executables once and reuse them.

```sh
python3 benchmarks/studies/ffmpeg/webp/replay.py all --prepare /tmp/vive-webp-clients
python3 benchmarks/studies/ffmpeg/webp/replay.py all --prepared /tmp/vive-webp-clients --blocks 0
python3 benchmarks/studies/ffmpeg/webp/replay.py predictor --prepared /tmp/vive-webp-clients
```

The defaults use the primary checkout's retained `.research-cache/ffmpeg/webp-lossless/reference` assets. Another host can supply the following paths.

| Option or environment variable | Input |
| --- | --- |
| `--compiler` or `NATIVE_C` | Checked Core `nativeC` executable |
| `--core` | Matching Core checkout containing `std/bit_reader.vive` and the runtime headers, when the compiler is installed separately |
| `--ffmpeg-source` or `VIVE_WEBP_FFMPEG_SOURCE` | FFmpeg 8.1.1 source at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` |
| `--stock-build` or `VIVE_WEBP_FFMPEG_BUILD` | Configured FFmpeg build with WebP registration and static libavcodec/libavutil. When archives are absent, preparation builds a minimal WebP codec from the supplied source with `--jobs` workers |
| `--ffmpeg` or `VIVE_WEBP_FFMPEG` | Independent stock FFmpeg 8.1.1 CLI with WebP input and ARGB rawvideo output |
| `--samples` or `VIVE_WEBP_FATE` | FATE's `webp` directory containing `rgb_lossless.webp`, `rgb_lena_lossless.webp` and `dual_transform.webp` |
| `--large` or `VIVE_WEBP_GOOGLE` | `webp_js/test_webp_js.webp` from libwebp `4fa21912338357f89e4fd51cf2368325b59e9bd9` |

Preparation applies the retained decoder changes to a public Vive base and links the historical WebP descriptor ahead of FFmpeg's stock archive. FFmpeg's original registry resolves the descriptor. The temporary Core modules omit the retired `import storage` declaration when the selected compiler uses implicit storage. Each arm's original revision and source changes are recorded with the shipped sources. [Decoder sources and provenance](sources/README.md) · [Historical measurement registry](../../../coverage/webp-history.json)
