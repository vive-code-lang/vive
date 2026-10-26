# H.264 CAVLC entropy decoding

The optional `--enable-libvive-h264-cavlc` switch replaces the residual decoder called by FFmpeg 8.1.1's registered H.264 decoder. Vive decodes the entropy syntax, places signed coefficients using FFmpeg's scan and quantizer, and checks input and output bounds. When disabled, FFmpeg compiles its stock residual body and initializes its original VLC tables. When enabled, Vive's immutable tables require no initialization; a refusal returns `AVERROR_INVALIDDATA`, with no stock residual retry.

[bits.vive](bits.vive) implements unsigned and signed Exp-Golomb using Core's [MSB-first bit reader](../../../core/std/bit_reader.vive). [cavlc.vive](cavlc.vive) implements `coeff_token`, trailing-one signs, adaptive levels and level escape codes, `total_zeros`, `run_before`, and coefficient placement in scan order. It covers 16-coefficient blocks, 15-coefficient AC blocks, and 4:2:0 / 4:2:2 chroma DC blocks. Up to sixteen bounded calls each retain one decoded level until every bit has been validated; there is no heap allocation. [scatter.vive](scatter.vive) applies the supplied scan and optional dequantizer, writing only nonzero-coded positions so successive CAVLC residual calls can share an 8×8 destination.

FFmpeg still parses the slice and macroblock, computes `nC` from its neighboring block counts, chooses the scan/quantizer and owns their backing storage. The [adapter](vive_h264_entropy_adapter.h) gives Vive the actual capacity at all six residual call sites, then commits FFmpeg's cursor and neighbor-count cache on success. CABAC, motion prediction, inverse transforms, deblocking and scheduling stay upstream in this configuration. The standalone Exp-Golomb exports are exercised separately; the patch does not replace FFmpeg's other Golomb call sites. [Registered patch](ffmpeg.patch) · [Results](results.json)

The public Core boundary is:

| Export | Inputs | Success |
| --- | --- | --- |
| `h264_ue`, `h264_se` | RBSP byte view, starting bit, exclusive bit limit, eight-byte output | Writes an unsigned/signed little-endian 64-bit value and returns the first unread bit. Accepts at most 63 leading zeroes. |
| `h264_cavlc` | RBSP byte view, starting bit, exclusive bit limit, `nC`, `max_coeff`, 68-byte output | Returns the first unread bit. Output is a little-endian `u32 TotalCoeff` followed by 16 signed `i32` coefficients in increasing scan index, before inverse quantization. Failure leaves the entire output and next-bit result unchanged. |
| `h264_cavlc_apply` | Previous residual output; FFmpeg's scan, optional native-endian quantizers, destination view, block length, sample width and byte order | Checks each addressed scan index before any store, applies FFmpeg's 32-bit multiplication/rounding rule if requested, writes native-endian 16- or 32-bit coefficients, and returns `TotalCoeff`. |

Use `nC = 0…16` with `max_coeff = 15` or `16`; `nC = -1` with `4` and `nC = -2` with `8` name the chroma DC tables. Negative contexts are transported as unsigned 64-bit two's-complement values. The level prefix ceiling of 28 follows this pinned FFmpeg. For example, `01 | 1 | 010` at `nC=0` means one trailing one, negative sign, two preceding zeros: the result has `−1` at index 2 and consumes six bits. A shorter logical view refuses even when the backing byte contains the missing bits.

The registered build and pristine stock binary produced identical pixels for **324 frames (22,533,120 bytes)** over twelve streams. Private trace relinks matched **235,201 complete residual records** in order: input bit, output bit, predicted `nC`, maximum, total, and every unscaled coefficient. The interlaced 10-bit 4:2:2 clip exercised 12,284 residuals, including 1,466 chroma DC calls. Two CABAC streams matched pixels without invoking CAVLC. Refusing only call 60,000 in the real Baseline transcode made FFmpeg exit with status 183 after writing 2,211,840 of the expected 4,423,680 bytes. This refusal was injected after stream discovery; FFmpeg can retry a speculative stream probe without affecting the later decode.

Separate tests matched FFmpeg's original `decode_residual` on 419 authored coefficient blocks across all six VLC contexts, including an absolute level of 16,777,400. The checked implementation passed 420 authored outputs and 4,950 truncated logical views; ASan/UBSan also exercised 48,984 truncated inputs with physical storage ending at the last available byte. Native-endian scatter checks exercised both byte orders and widths on arm64 macOS; no big-endian machine or speed comparison was tested. The results establish the tested registered paths, not general H.264 conformance.

## Reproduce

Use the [pinned FFmpeg tarball/build workflow](../upstream/build.py). Set `CORE` to a built checkout of Core at `fc5d5d5307b5efda65744ae73528238c06740a34`. The scripts compile against that snapshot's standard library and runtime, even while the live checkout changes. Set `STOCK` to a stock build of FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` configured for H.264 decoding and rawvideo output; the existing [H.264 build helper](../upstream/h264_idct_build.py) can build it. Run from the Vive repository root:

```sh
PORT=ports/ffmpeg/h264_entropy
WORK=.research-cache/ffmpeg/h264-cavlc
python3 "$PORT/check.py" --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" \
  --ffmpeg-source "$STOCK/src" --out "$WORK/authored" --sanitize
python3 "$PORT/stock_check.py" --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" \
  --stock-build "$STOCK" --out "$WORK/observer"
python3 "$PORT/build.py" --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" \
  --archive .research-cache/ffmpeg/n8.1.1.tar.gz --out "$WORK/registered"
python3 "$PORT/registered_check.py" --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" \
  --stock-build "$STOCK" --registered-build "$WORK/registered/vive" --out "$WORK/qualification"
```

The last command tests the tracked Baseline and top-field-first 4:2:2 fixtures. Add `--idct-evidence DIR` to include streams generated by [h264_idct_blocks_check.py](../h264_idct_blocks_check.py) with its `--evidence` option; add `--ffprobe /path/to/ffprobe` to record pixel formats, field order and frame counts. The [tracked 4:2:2 clip](fixtures/yuv422p10le-field.h264) was produced by that deterministic test generator with FFmpeg 7.1/libx264. Both trace binaries are private relinks: their hooks are absent from the production binary. Source trees and generated binaries remain outside Git.

## Provenance

The syntax and level rules follow [ITU-T H.264, clauses 9.1–9.2](https://www.itu.int/rec/T-REC-H.264-202408-I/en). The generated [VLC tries](tables.vive) derive from the numeric codebooks in [FFmpeg 8.1.1 libavcodec/h264_cavlc.c](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_cavlc.c), copyright © 2003 Michael Niedermayer. Those tables, the adapted scatter code and FFmpeg-specific adapter retain **LGPL-2.1-or-later**. The patch also retains upstream terms for FFmpeg source context. [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../upstream/licenses/COPYING.LGPLv3) · [Vive licensing](../../../docs/licensing.md). The configure switch requires `--enable-version3` like the other Vive-backed FFmpeg packages.

```sh
python3 ports/ffmpeg/h264_entropy/generate_tables.py "$STOCK/src"
```
