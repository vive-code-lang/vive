# Registered Vive integrations in FFmpeg

## Integration guides

Use the [combined media build](media.md) for the maintained multi-component executable. Individual guides describe the specific callbacks, supported profiles, fault controls and retained measurements:

- Audio: [G.711](#g711), [PCM24](pcm24.md), [IMA ADPCM](ima.md), [FLAC decode](flac.md), and [FLAC encode](flac_encode.md).
- Images and video: [QOI](QOI.md), [PNG](png.md), [QuickTime Animation decode](qtrle.md) and [encode](qtrle_encode.md), [H.264 transforms](h264_idct.md) and [prediction](h264_pred.md), and [YUV4MPEG2](y4m.md).
- Earlier two-component build: [G.711 + QOI](COMBINED.md).

## G.711

The optional `--enable-libvive-g711` setting routes FFmpeg’s native `pcm_alaw` and `pcm_mulaw` encoders and decoders through the four checked Vive exports. FFmpeg still allocates the packet or frame, validates channel boundaries, and controls scheduling, timestamps, and I/O. The adapter passes exact logical byte lengths and returns an FFmpeg codec error if Vive refuses or reports an unexpected output length.

The arithmetic build (`67e0ba03`) and the table-only build (`03f6e1a1`) traversed packets with explicit Vive loops. The table-only build precomputed four lookup tables from checked scalar procedures. At `63f497a4` the four packet loops became `map` declarations. The reference interpreter ran their checked expansion, while the timed native compiler emitted its own C traversal and called the scalar mapper for each element. The mapped M5 timings belong to that renderer. Core `fc13a806` compiles the expanded loop itself. [AVCodec timing cohorts](../results/README.md)

On little-endian hosts each codec callback makes one bulk call. On big-endian hosts the adapter converts between FFmpeg’s native signed 16-bit samples and the S16LE byte ABI. The encode path converts bounded chunks on the stack and the decode path swaps its output in place.

## Build and check

From the Vive repository root, use Python 3.12+, a working native Core compiler, a C compiler, GNU Make, and Git. The upstream input is the FFmpeg n8.1.1 codeload archive for commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Both modes unpack into their own source and build directories. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

```sh
mkdir -p .research-cache/ffmpeg
curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 \
  -o .research-cache/ffmpeg/n8.1.1.tar.gz
python3 ports/ffmpeg/build.py --out .research-cache/ffmpeg/vive
python3 ports/ffmpeg/upstream/build.py
python3 ports/ffmpeg/upstream/build.py --vive-lib .research-cache/ffmpeg/vive/libvive_g711.a
python3 ports/ffmpeg/upstream/check.py --fate
```

For a second archive, use a fresh `--out`. You can link its `stock` directory to the previously checked reference. The checker reads its six passing FATE receipts and compares the new output to its files.

The resulting executables are `.research-cache/ffmpeg/vive-substitution/stock/ffmpeg` and `.research-cache/ffmpeg/vive-substitution/vive/ffmpeg`. The patched configure checks every entry point and links the supplied static archive through libavcodec’s ordinary native link dependencies.

The checker exercises all 65,536 signed 16-bit values and all 256 G.711 codewords in mono and stereo across packet boundaries. It exercises the byte-swapping branch with synthetic big-endian samples spanning five chunks, including on little-endian hosts. It relinks the same FFmpeg objects with four test substitutes and verifies that each callback reaches its substitute and that both refusal and a short reported write fail the command. `--fate` runs FFmpeg’s A-law and μ-law codec, raw-muxer and WAV-seek regression cases and directly compares the four encoded files. These tests use generated upstream fixtures and need no FATE sample download.

## Upstream notices

`vive-g711.patch` contains context from FFmpeg’s `configure` and `libavcodec/pcm.c`. Upstream retains copyright in that context. The PCM file credits Fabrice Bellard (2001). The configure script credits Fabrice Bellard (2000–2002), Diego Biurrun (2005–2008), and Mans Rullgard (2005–2008). FFmpeg’s default license is LGPL version 2.1 or later. The opt-in build selects FFmpeg’s version 3 license option, following the upstream configure convention for Apache-licensed external libraries. The original license texts are in [licenses](licenses). [Upstream licensing notes](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/LICENSE.md)

The Vive codec, adapter, and test substitutes are distributed under the [project license](../../../LICENSE).
