# Registered Vive integrations in FFmpeg

The paired build produces two sets of FFmpeg commands. Both start from FFmpeg 8.1.1. The `stock` build uses the upstream source. In the `vive` build, a provider supplies checked procedures for a particular FFmpeg caller. FFmpeg can still supply other stages of the same command. For example, an A-law encoder can run Vive on the samples while FFmpeg writes their WAVE container. [Standalone Vive commands](../README.md) · [Port acceptance criteria](../PORTING.md)

## Integration guides

| Task | Guide |
| --- | --- |
| Build both command sets and compare whole files | [Paired media build](media.md#build-and-compare) |
| Rebuild one provider in an existing product | [Incremental provider build](media.md#iterate-on-a-configured-provider) |
| Run FFmpeg's own regression tests | [FATE suites and failure reports](fate/README.md) |
| Identify which code a command contains | [Provider imports and local exports](media.md#provider-delivery) · [C definition audit](../definition-audit.md) |
| Check one audio callback | [G.711](#g711) · [PCM24](pcm24.md) · [IMA ADPCM](ima.md) · [FLAC decode](flac.md) · [FLAC encode](flac_encode.md) |
| Check one image or video callback | [QOI](QOI.md) · [PNG](png.md) · [QuickTime Animation decode](qtrle.md) and [encode](qtrle_encode.md) · [H.264 transforms](h264_idct.md) and [prediction](h264_pred.md) · [YUV4MPEG2](y4m.md) |
| Reproduce the two-codec experiment | [G.711 and QOI](COMBINED.md) |

## Prepare the source and compiler

Run the commands in these guides from the Vive repository root. Use Python 3.12+, the pinned Core Lean toolchain, Git, Clang, GNU Make and `curl`. FFmpeg needs NASM for x86 assembly. The paired media build also needs zlib headers. [Core toolchain setup](../../../core/README.md#try-it) · [FFmpeg source pin](../reference.py) · [Build and scratch cleanup](../../../docs/artifacts/README.md#build-and-scratch-cleanup)

```sh
(cd core && lake build nativeC)
ARCHIVE=.research-cache/ffmpeg/n8.1.1.tar.gz
mkdir -p .research-cache/ffmpeg
pin=239f2c733de417201d7ad3b3b8b0d9b63285b2b1
curl -fL "https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/$pin" -o "$ARCHIVE"
```

Reuse the archive if you already have it from `ports/ffmpeg/reference.py`. Each upstream builder extracts its own source tree and builds a control with the settings needed by its tests. Continue with the [paired media build](media.md#build-and-compare) or try the smaller G.711 integration below.

## G.711

The `--enable-libvive-g711` setting routes FFmpeg's `pcm_alaw` and `pcm_mulaw` encoders and decoders through four checked exports. FFmpeg allocates the packet or frame and supplies the logical byte lengths. A refused conversion or an unexpected output length becomes a codec error. Little-endian hosts make one bulk call per callback. On big-endian hosts the adapter converts input samples in bounded chunks on encode and swaps the output in place on decode. [Checked source](../g711.vive) · [FFmpeg adapter](vive-g711.patch)

## Build and check

After the [shared setup](#prepare-the-source-and-compiler), build the audio archive. Run the G.711 builder once for stock and once with the archive to produce `stock/ffmpeg` and `vive/ffmpeg` under `.research-cache/ffmpeg/vive-substitution/`.

```sh
python3 ports/ffmpeg/build.py --audio-only --out .research-cache/ffmpeg/g711-lib
python3 ports/ffmpeg/upstream/build.py
python3 ports/ffmpeg/upstream/build.py --vive-lib .research-cache/ffmpeg/g711-lib/libvive_g711.a
python3 ports/ffmpeg/upstream/check.py --fate
```

The checker compares all 65,536 signed 16-bit inputs and 256 codewords for each law across packet boundaries in mono and stereo. It simulates byte swapping and relinks the same objects with refusing or short-writing substitutes to check dispatch and error propagation. `--fate` adds six upstream codec, raw-muxer and WAVE-seek tests using generated fixtures. [Checker](check.py)

The timings for the arithmetic (`67e0ba03`), table (`03f6e1a1`) and mapped (`63f497a4`) implementations use different packet loops. The mapped native renderer emitted a C traversal. Core `fc13a806` switched to compiling the expanded checked loop itself. [Timing cohorts and inputs](../results/README.md)

## Upstream notices

`vive-g711.patch` contains context from FFmpeg’s `configure` and `libavcodec/pcm.c`. Upstream retains copyright in that context. The PCM file credits Fabrice Bellard (2001). The configure script credits Fabrice Bellard (2000–2002), Diego Biurrun (2005–2008), and Mans Rullgard (2005–2008). FFmpeg’s default license is LGPL version 2.1 or later. The opt-in build selects FFmpeg’s version 3 license option, following the upstream configure convention for Apache-licensed external libraries. The original license texts are in [licenses](licenses). [Upstream licensing notes](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/LICENSE.md)

The Vive codec, adapter, and test substitutes are distributed under the [project license](../../../LICENSE).
