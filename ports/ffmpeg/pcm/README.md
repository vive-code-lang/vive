# Registered linear PCM

This port runs checked Vive sample conversion inside FFmpeg 8.1.1's registered PCM encoders and decoders. FFmpeg still owns packet and frame allocation, channel layout, timestamps, and handling of incomplete packets. The checked procedures read and write bounded byte views once per interleaved buffer or once per planar channel. Neither direction allocates a temporary sample buffer.

| Wire layout | FFmpeg registrations, both encode and decode |
| --- | --- |
| Packed 8-bit | `pcm_s8`, `pcm_u8` |
| Packed 16-, 24-, 32-bit | Signed and unsigned, little- and big-endian (12 codecs) |
| Packed 64-bit integer | `pcm_s64le`, `pcm_s64be` |
| Packed floating point | 32- and 64-bit IEEE encodings, little- and big-endian (4 codecs) |
| Planar signed integer | `pcm_s8_planar`, `pcm_s16le_planar`, `pcm_s16be_planar`, `pcm_s24le_planar`, `pcm_s32le_planar` |

FFmpeg stores 24-bit samples in the high three bytes of a native S32 lane. Its native 8-bit frame lanes are unsigned. The adapter chooses an endian layout and an optional sign-bit bias. Three scalar Vive procedures implement those two conventions. The same-width maps transport float bit patterns, including signed zero and NaN payloads, without floating-point arithmetic. [Checked source](linear.vive) · [Registered adapter](linear_pcm.h)

The callback checks each native plane against its own backing AVBufferRef. A refused conversion releases the incomplete packet or frame without publishing it. A complete channel group followed by a truncated group follows FFmpeg's normal packet policy. Specialized wire formats in upstream `pcm.c` still use FFmpeg's DAUD, SGA, LXF, VIDC and scaled F16LE/F24LE implementations. DVD and Blu-ray PCM have separate upstream codec implementations. G.711 and the pre-existing signed S24BE experiment keep their checked callbacks when those configure options are enabled. [Pinned upstream codec](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pcm.c)

## Reproduce

From the repository root, place the pinned FFmpeg archive at `.research-cache/ffmpeg/n8.1.1.tar.gz` using the existing port fixture instructions. Set `core` to the Core source directory containing the built nativeC executable.

```sh
base=.research-cache/ffmpeg/linear-pcm
core=core
python3 ports/ffmpeg/pcm/build.py --out "$base" \
  --native-c "$core/.lake/build/bin/nativeC" --runtime "$core/runtime"
python3 ports/ffmpeg/pcm/build.py --mode vive --test-hooks --out "$base/hooks" \
  --native-c "$core/.lake/build/bin/nativeC" --runtime "$core/runtime"
python3 ports/ffmpeg/pcm/check.py --build "$base" --hooks "$base/hooks" \
  --source-control "$core" --report "$base/registered.json"
```

The qualification used Apple Clang 21 on arm64 and the compiler and runtime from Vive revision `fc5d5d5307b5efda65744ae73528238c06740a34`. This revision includes `fc13a806`, which removed the whole-map C replacement. The ordinary checked program performs the bounds checks, per-sample loads and private scalar calls, and output writes. For each of the 25 codecs, its public AVCodec API encoded and decoded mono, stereo and nine-channel audio. Results matched pristine FFmpeg and an independent signed arithmetic model for 404,751 input sample values per direction. The suite covers both complete 8- and 16-bit domains, nonzero discarded S32 low bytes for 24-bit encoding, float payloads, unaligned packets and extended planar channels. It matched sample counts, timestamps and status for complete buffers and 50 incomplete packets. All 50 forced short destinations and all 25 physically shortened encoder frame spans produced no output. Each of the 21 exported maps also passed direct misalignment, overlap, short-output, empty-input and applicable partial-lane cases. Both byte orders ran in these direct map tests on little-endian hardware. [Per-codec results](registered-fc5d5d53.json)

A second test changed one bit in each of the three private Vive scalar procedures, compiled the changed source, and relinked the very same production libavcodec object against it. All 50 codec directions then changed that exact bit in each of 1,190 output sample lanes. The AVCodec status, frame size and timestamps stayed equal to the original. The earlier `f9f35e72` compiler also passed the stock comparisons but emitted a native whole-map loop. Its record is retained as a historical comparison. [Source-only change results](registered-fc5d5d53.json) · [Historical run](registered-f9f35e72.json)

## Combined builds

Apply the upstream configure additions through the existing media builder's common-base merge. Apply the codec source hunks in G.711, PCM24, linear PCM order. Add the `pcm` directory to the configure include path, link `libvive_linear_pcm.a`, and enable `--enable-libvive-linear-pcm` alongside the existing flags. In this configuration the old S24BE callback handles that format. The remaining 24 family registrations use the new maps. The combined `pcm.o` has references to all 21 family exports and six earlier exports. The optional coexistence check compares real S24BE, G.711, S24LE, U16BE and planar S16BE calls with stock using an instrumented combined FFmpeg and a stock build with G.711 enabled.

```sh
python3 ports/ffmpeg/pcm/check.py --build "$base" --hooks "$base/hooks" \
  --combined "$combined/vive" --legacy-stock "$legacy/stock"
```

The patch retains short upstream configure and codec context under FFmpeg's LGPL terms. The adapter, Vive implementation and qualification code use the repository license. [FFmpeg patch](linear-pcm.patch) · [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../upstream/licenses/COPYING.LGPLv3)
