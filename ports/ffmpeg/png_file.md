# Static PNG decoding in the standalone Vive media CLI

The native FFmpeg PNG and APNG decoders also expose original-depth frames, per-frame metadata and animation composition. [Registered decoding](png_images/decode/README.md)

See [PNG encoding](png_encode.md) for the reverse command and [the upstream PNG integration](upstream/png.md) for the separate FFmpeg build.

The standalone decoder accepts all 15 static PNG color type and bit depth
combinations. It returns a dense, top-to-bottom RGBA8 frame from either
ordinary scanlines or Adam7 passes.

| Color type | Accepted sample depths |
| --- | --- |
| Grayscale | 1, 2, 4, 8, 16 |
| RGB | 8, 16 |
| Indexed | 1, 2, 4, 8 |
| Grayscale with alpha | 8, 16 |
| RGBA | 8, 16 |

```sh
python3 ports/ffmpeg/build.py --out .research-cache/ffmpeg/standalone-png
.research-cache/ffmpeg/standalone-png/vive-ffmpeg \
  -f image2pipe -c:v png -i input.png -pix_fmt rgba -f rawvideo output.rgba
```

The video build requires zlib. The standalone decoder does not link FFmpeg
libavcodec. [CLI usage and cross-codec checks](results/png/standalone/image-cli.md).

## Checked stages

* `png_file_header` verifies the eight-byte signature, the type, size and
  CRC32 of the first IHDR, its two dimensions, bit depth, color type, methods
  and interlace flag. It returns width and height independently, even if the
  caller supplied only those first 33 file bytes. Dimensions must be nonzero
  and the image must contain at most 67,108,864 pixels.
* `png_file_plan` walks the entire immutable file, verifies each chunk's range
  and CRC32 over its type and data, and computes the exact compressed and
  inflated workspace sizes. It enforces a single first IHDR, consecutive IDAT
  chunks and a final, empty IEND. Indexed images require a PLTE whose entry
  count fits the declared depth. An indexed tRNS follows PLTE and may supply
  alpha for a prefix of its entries. RGB accepts an optional suggested PLTE.
  Gray and RGB accept a transparency key. Unknown critical chunks and APNG control/data chunks
  are refused. Other ancillary information is skipped after checking its
  range, four ASCII type letters and CRC. The decoder accepts one complete
  datastream per file and at most 536,870,912 total IDAT payload bytes.
* `png_file_collect` copies only the planned IDAT payloads from that same
  immutable file. The small [C adapter](png_file.c) owns scratch allocation
  and calls system zlib's `uncompress2`. It supplies the exact filtered size
  from Vive and requires the complete zlib stream to produce exactly that
  size. Any unused compressed bytes must be confined to the final IDAT.
  This includes zero-length IDAT chunks. [W3C PNG Third Edition, IDAT](https://www.w3.org/TR/png-3/#11IDAT).
* `png_file_render` computes each pass's origin, strides, width and height,
  skips empty passes, resets the prior row at each pass and consumes exactly
  the expected scanlines. It calls the [selected checked row transform](png.vive)
  for all five filters. It scatters each pass's real pixels into dense RGBA.
  Each packed pass row rounds up to a whole byte independently. Filter distance
  rounds up to one byte for packed samples. The scatter ignores row padding
  and compares transparency keys before converting samples to display depth.
  [Checked parser](png_file.vive) · [Checked raster](png_file_raster.vive) ·
  [W3C PNG Third Edition, tRNS](https://www.w3.org/TR/png-3/#11tRNS).

The renderer passes exactly the current row to the checked filter with
`filtered[pos,n]` and `row[0,n]`. Earlier measurements compared these windows
to full-width processing for RGB8/RGBA8. [Historical row-window measurements](results/png/windows/)

## Sample conversion

Grayscale expands to three equal color channels. Packed samples use the high
bits of each byte first. Gray16 and 16-bit alpha round to 8 bits and saturate.
RGB48 and RGBA64 use the fixed-point RGB to 15-bit luma/chroma and back
conversion used by pinned FFmpeg's default RGBA output at the original image
size. This accounts for one-code differences from simple high-byte rounding.
The port implements that calculation in Vive. [Checked sample conversion](png_file_samples.vive)
· [Pinned FFmpeg RGB input conversion](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswscale/input.c)
· [Pinned FFmpeg full-chroma output](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswscale/output.c).

Gray and RGB keys compare at the original bit depth, including low bits of
16-bit samples that disappear in RGBA8. A palette entry without an alpha
value is opaque. An out-of-range palette index displays as opaque black for
error recovery, as required by PNG Third Edition. [Transparency](https://www.w3.org/TR/png-3/#11tRNS)
· [PNG Third Edition, section 13.1](https://www.w3.org/TR/png-3/).

Stock FFmpeg 8.1.1 ignores grayscale transparency at depth 1. At depths 2
and 4 it compares expanded pixels with the unexpanded key. A nonzero key
can therefore leave an opaque pixel where PNG specifies transparency. The
FFmpeg CLI uses this pinned behavior. Direct callers choose the PNG rules
with `vive_png_file_decode` or the FFmpeg rules with `vive_png_file_decode_ffmpeg`.
Both entries use the same checked parser and raster. [Direct, CLI and registered comparisons](results/png/standalone/stock-transparency-macos.json) · [Pinned decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pngdec.c).

## Public C ABI

```c
bool vive_png_file_header(const uint8_t *src, size_t length,
                          uint64_t *width, uint64_t *height);
bool vive_png_file_decode(const uint8_t *src, size_t length,
                          uint8_t *rgba, size_t capacity, uint64_t *written);
bool vive_png_file_decode_ffmpeg(const uint8_t *src, size_t length,
                                 uint8_t *rgba, size_t capacity, uint64_t *written);
```

The source bytes remain immutable throughout the call. The caller provides
disjoint input, output and result locations. On success the decoder writes
exactly `width * height * 4` bytes and stores that count in `written`. It
renders into private memory and publishes only after all stages succeed,
including zlib integrity, scanline filters and pixel assembly. Refusal
leaves the destination and scalar results untouched. A caller can reuse the
remaining capacity after a shorter successful decode. The host allocates
filtered bytes, a temporary contiguous IDAT buffer and a row/image arena
containing one previous row and the unpublished image.
The compressed buffer is freed before the arena is allocated. [ABI declarations](png_file.h).

The file API emits only RGBA8. Animated PNG, color management, ancillary
metadata reporting, orientation, and native 16-bit output are outside this
profile. The earlier registered decoder work runs inside FFmpeg. [Registered
PNG/APNG decoder](upstream/png.md).

## Reproduce pixel and refusal checks

```sh
python3 ports/ffmpeg/png_file_check.py \
  --reference .research-cache/ffmpeg/vive-png-scanlines/stock/ffmpeg \
  --fate-images .research-cache/ffmpeg/vive-png-scanlines/stock/tests/data/images \
  --cli .research-cache/ffmpeg/standalone-png/vive-ffmpeg --direct --sanitize \
  --report .research-cache/ffmpeg/png-standalone-check.json
```

The driver sends independently drawn PNGs through pinned FFmpeg and the
standalone CLI. For 16-bit input it also feeds the original sample values
through the stock rawvideo path to obtain an RGBA8 oracle independent of the
stock PNG parser. It checks named files, pipes, malformed inputs, workspace
refusal, preserved output sentinels and RGB24, gray16be and RGB48be
upstream-generated FATE images.
[Fixture and oracle driver](png_file_check.py) · [macOS qualification](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/png/standalone/samples-macos.json).
