# JPEG 2000 decoder headers

This partial port targets FFmpeg 8.1.1 `libavcodec/jpeg2000dec.c`. The registered FFmpeg decoder still uses its upstream C implementations. The two adapter headers here are drafts for that translation unit.

| Surface module | Implemented procedures |
| --- | --- |
| `size.vive` | SIZ dimensions, tile grid, component mapping, pixel-format matching and selection |
| `coding.vive` | CAP, COD, COC, QCD, QCC and RGN header grammar and state updates |
| `segments.vive` | TLM, PLT, CRG, CPF, progression changes and SOT payloads |
| `boxes.vive` | JP2 codestream search, palette, channel definition, colour and resolution boxes |
| `headers.vive` | Main and tile-part marker order, segment lengths, error paths and dispatch, including packed headers and SOD stream setup |

On Apple M5, `nativeC export-many` and Clang object compilation exited 0 for all ten roots. The two independent `j2km_aux` and `j2km_sot` roots linked into a shared library. Ten literal valid and malformed examples matched their expected statuses, byte counts and returned fields, including truncated SOT, out-of-range tile-part length/index, invalid TLM flags and an unterminated PLT length. The integrated decoder, upstream differential, native Xeon and FATE checks are pending.

To reproduce an export from the repository root, run:

```sh
mkdir -p /tmp/vive-j2k-markers
src=ports/ffmpeg/jpeg2000/markers/segments.vive
core/.lake/build/bin/nativeC export-many "$src" /tmp/vive-j2k-markers \
    j2km_aux vive_j2km_aux j2km_poc vive_j2km_poc j2km_sot vive_j2km_sot \
    --trust-foreign-module "$src"
clang -std=c11 -O2 -Icore/runtime -c /tmp/vive-j2k-markers/vive_j2km_sot.c \
    -o /tmp/vive-j2k-markers/j2km_sot.o
```

Resume by implementing the remaining FFmpeg host bindings for boxes, POC, SOT, packed buffers and main-header dispatch. Compile the existing SIZ and coding adapters against the pin, wire the roots into `jpeg2000dec.c`, and compare registered outputs and malformed-input status and cursor behavior against the stock decoder. Preserve the stock pixel-format lists above the SIZ adapter.
