# Registered linear PCM

This guide covers 25 linear PCM layouts in FFmpeg 8.1.1, each with an encoder and a decoder. Use the isolated build to check sample conversion, the registry probe for combinations of providers, and the layout experiment to reproduce the compiler comparison. [Isolated build](#reproduce) · [Complete PCM registry](#complete-pcm-registry) · [Layout experiment](#finite-layout-parameters)

FFmpeg still owns packet and frame allocation, channel layout, timestamps, and handling of incomplete packets. The checked procedures read and write bounded byte views once per interleaved buffer or once per planar channel. Neither direction allocates a temporary sample buffer.

| Wire layout | FFmpeg registrations, both encode and decode |
| --- | --- |
| Packed 8-bit | `pcm_s8`, `pcm_u8` |
| Packed 16-, 24-, 32-bit | Signed and unsigned, little- and big-endian (12 codecs) |
| Packed 64-bit integer | `pcm_s64le`, `pcm_s64be` |
| Packed floating point | 32- and 64-bit IEEE encodings, little- and big-endian (4 codecs) |
| Planar signed integer | `pcm_s8_planar`, `pcm_s16le_planar`, `pcm_s16be_planar`, `pcm_s24le_planar`, `pcm_s32le_planar` |

FFmpeg stores 24-bit samples in the high three bytes of a native S32 lane. Its native 8-bit frame lanes are unsigned. The adapter chooses an endian layout and an optional sign-bit bias. Three scalar Vive procedures implement those two conventions. The same-width maps transport float bit patterns, including signed zero and NaN payloads, without floating-point arithmetic. [Checked source](linear.vive) · [Registered adapter](linear_pcm.h)

The callback checks each native plane against its own backing AVBufferRef. A refused conversion releases the incomplete packet or frame without publishing it. A complete channel group followed by a truncated group follows FFmpeg's normal packet policy. The separate special PCM option handles DAUD, SGA, LXF, VIDC and scaled F16LE/F24LE. DVD and Blu-ray run through their own checked payload adapters. [Special PCM](special/README.md) · [Disc PCM](disc/README.md). G.711 and the pre-existing signed S24BE experiment keep their checked callbacks when those configure options are enabled. [Pinned upstream codec](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pcm.c)

## Reproduce

From the repository root, prepare the pinned FFmpeg archive and compiler. Set `ARCHIVE` to the archive path. The first build produces stock and checked libraries. The second enables test hooks for forced refusals. The probe writes the per-codec observations to `registered.json` in the scratch directory. Passing `--source-control` also checks the effect of a one-bit change in the private conversion procedures. [Source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)

```sh
base=$(mktemp -d)
core=core
python3 ports/ffmpeg/pcm/build.py --archive "$ARCHIVE" --out "$base" \
  --native-c "$core/.lake/build/bin/nativeC" --runtime "$core/runtime"
python3 ports/ffmpeg/pcm/build.py --archive "$ARCHIVE" --mode vive --test-hooks --out "$base/hooks" \
  --native-c "$core/.lake/build/bin/nativeC" --runtime "$core/runtime"
python3 ports/ffmpeg/pcm/check.py --build "$base" --hooks "$base/hooks" \
  --source-control "$core" --report "$base/registered.json"
```

### Recorded conversion checks

The fixed producer at `78e39b8c` used Apple Clang 21 on arm64 and the compiler and runtime from Vive revision `fc5d5d5307b5efda65744ae73528238c06740a34`. This revision includes `fc13a806`, which removed the whole-map C replacement. The ordinary checked program performs the bounds checks, per-sample loads and private scalar calls, and output writes. For each of the 25 codecs, its public AVCodec API encoded and decoded mono, stereo and nine-channel audio. Results matched pristine FFmpeg and an independent signed arithmetic model for 404,751 input sample values per direction. The suite covers both complete 8- and 16-bit domains, nonzero discarded S32 low bytes for 24-bit encoding, float payloads, unaligned packets and extended planar channels. It matched sample counts, timestamps and status for complete buffers and 50 incomplete packets. All 50 forced short destinations and all 25 physically shortened encoder frame spans produced no output. Each of the 21 exported maps also passed direct misalignment, overlap, short-output, empty-input and applicable partial-lane cases. Both byte orders ran in these direct map tests on little-endian hardware. [Per-codec results](registered-fc5d5d53.json)

A second test changed one bit in each of the three private Vive scalar procedures, compiled the changed source, and relinked the very same production libavcodec object against it. All 50 codec directions then changed that exact bit in each of 1,190 output sample lanes. The AVCodec status, frame size and timestamps stayed equal to the original. The earlier `f9f35e72` compiler also passed the stock comparisons but emitted a native whole-map loop. Its record is retained as a historical comparison. [Source-only change results](registered-fc5d5d53.json) · [Historical run](registered-f9f35e72.json)

## Combined builds

The [paired media builder](../upstream/media.md#build-and-compare) applies the configure additions. For the historical coexistence check, set `combined` to the paired build root with test hooks and `legacy` to the G.711 build root. Apply the codec source hunks in G.711, PCM24, linear PCM order. Add the `pcm` directory to the configure include path, link `libvive_linear_pcm.a`, and enable `--enable-libvive-linear-pcm` alongside the existing flags. In this configuration the old S24BE callback handles that format. The remaining 24 family registrations use the new maps. The combined `pcm.o` has references to all 21 family exports and six earlier exports. The optional coexistence check compares real S24BE, G.711, S24LE, U16BE and planar S16BE calls with stock using an instrumented combined FFmpeg and a stock build with G.711 enabled.

```sh
python3 ports/ffmpeg/pcm/check.py --build "$base" --hooks "$base/hooks" \
  --combined "$combined/vive" --legacy-stock "$legacy/stock"
```

The patch retains short upstream configure and codec context under FFmpeg's LGPL terms. The adapter, Vive implementation and qualification code use the repository license. [FFmpeg patch](linear-pcm.patch) · [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../upstream/licenses/COPYING.LGPLv3)


## Complete PCM registry

One FFmpeg build enabled the G.711, previous S24BE, linear PCM, special PCM and disc PCM patches together. The public AVCodec fixture opened and exercised all 31 encoders and 35 decoders named `pcm_*` in FFmpeg 8.1.1. The unmodified stock build advertised the same names. The test checks bytes and metadata as well as registration. This receipt uses the disc payload option. The additional checked disc framing option controls header interpretation, packet sizing and DVD pending-byte handling; FFmpeg retains AV object allocation and context fields. The registry fixture verifies the exact disc object symbols for the selected configuration. [Payload-only receipt](registry.json) · [Disc-framing receipt](registry-framing.json) · [Disc framing](disc/framing/README.md)

The combined diagnostic build takes the five patches in G.711, PCM24, linear PCM, special PCM and disc PCM order and enables both `VIVE_LINEAR_PCM_TESTS` and `VIVE_SPECIAL_PCM_TESTS`. With an uninstrumented linear-only and special-only build as controls, rerun the public tests with:

```sh
python3 ports/ffmpeg/pcm/registry_check.py --stock "$stock" --combined "$combined" \
  --linear-control "$linear_control" --special-control "$special_control" \
  --revision "$core_revision" --out "$base/registry.json"
```

## Finite layout parameters

The current producer gives each sample policy the byte layout of its input and output. For example, `I:U16Order` and `O:U16Order` independently select the tagged little- or big-endian layout. The tags become the `l` and `b` of the existing public names. Reusing one parameter couples the two endpoints. Each combination becomes a concrete checked procedure with the same private scalar call, bounds checks and refusal paths. A layout tag can appear only in the generated procedure name; the endpoints are typed byte layouts. Duplicate generated names use the ordinary declaration error. [Standard layout sets](../../../core/std/byte_layouts.vive) · [Elaborator](../../../core/Vive/Core/LayoutFamilies.lean)

The fixed producer at `78e39b8c` used 509 `o200k_base` tokens including comments. The new producer uses 329, or 400 when charging all four shared layout declarations. The `cl100k_base` counts are 508, 328 and 407. All 21 exported C files (76,169 bytes total) and objects (22,120 bytes) compared byte for byte. The same FFmpeg objects linked to the new archive repeated the registered codec and refusal suite, the per-source changed-bit control, four coupled/reverse/inplace cases and eleven invalid declarations or private entries. The exact published compiler and runtime at `e7c2ebc4` repeated these results. [Raw observations and qualification](layout-results.json)

For the source comparison, 12 balanced blocks on an Apple M5 Max compiled all 21 exports through separate nativeC invocations. Median wall times were 269.74 ms for the old compiler and source, 260.00 ms for the experimental compiler and old source, and 280.20 ms for the experimental compiler and layout families. These measurements include process startup. To repeat them, point `--fixed-core` at the frozen `fc5d5d53` toolchain, `--candidate-core` at this Core, and `--ffmpeg` at the prepared stock, production and hooked builds from the previous section.

```sh
python3 ports/ffmpeg/pcm/layouts.py --fixed-core "$fixed_core" --candidate-core "$core" \
  --ffmpeg "$base" --blocks 12 --out "$base/layouts.json"
```

## Shared bit reversal

D-Cinema PCM reverses the low 16 bits of each sample. SMPTE 302M reverses each wire byte within a packed sample pair. Both use the same ordinary Core procedure. The byte operation takes the high eight bits of a reversed halfword and uses the existing checked `tabulate u8 256` declaration. [Shared procedures](../../../core/std/bit_reverse.vive)

Across the two producers this removes 213 `o200k_base` tokens, or 38 after charging the shared module. With `cl100k_base` the net saving is 37 tokens. Under `e7c2ebc4` and Apple Clang on arm64, all 18 object files compared byte for byte with the original `758fb299` producers. Sixteen generated C files also matched. The S302M pack and unpack files each grew by 19 C source bytes. The public codec and refusal checks ran with the same FFmpeg objects relinked to the new archives. A separate test reversed all 65,536 possible low halfwords at both widths with two high-word patterns. [Per-export sizes, source counts and codec observations](bit-reverse-results.json)

```sh
python3 ports/ffmpeg/pcm/bit_reverse.py --core "$core" --compiler-revision "$core_revision" \
  --special "$special_pcm_build" --s302m "$aes3_build" --out "$base/bit-reverse-results.json"
```
