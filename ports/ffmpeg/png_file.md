# Static PNG decoding in the standalone Vive media CLI

The standalone decoder accepts gray8, gray-alpha8, RGB8 and RGBA8 PNG files, with
ordinary rows or Adam7 interlacing. It returns dense RGBA8 in top-to-bottom,
left-to-right order. Grayscale samples fill all three color channels. Gray and
RGB pixels are opaque unless they match a `tRNS` key. Images with alpha
retain their encoded alpha. Stored sample values are
returned without color management or metadata orientation.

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
  chunks and a final, empty IEND. It validates an optional truecolor PLTE and
  gray or RGB tRNS before IDAT. Unknown critical chunks and APNG control/data chunks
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
  An 8-bit RGB tRNS compares the low byte of each big-endian 16-bit sample.
  [Checked parser](png_file.vive) · [Checked raster](png_file_raster.vive) ·
  [W3C PNG Third Edition, tRNS](https://www.w3.org/TR/png-3/#11tRNS).

The renderer calls the existing row filter with `filtered[pos,n]` and
`row[0,n]`. Core checks both bounds before the call. The filter receives
exactly the bytes in this pass row and writes the reconstructed data into
the previous-row buffer. At 512 × 384 RGBA8 the 720 Adam7 rows now process
786,432 pixel bytes. The earlier full-width renderer processed 1,474,560
bytes and copied every residual byte into a second row buffer. Two
interlaced whole-file workloads took 0.897× and 0.856× their earlier times
on the Xeon. The ordinary-file interquartile ranges included parity.
[Checked windows, numeric-offset control and raw observations](results/png/windows/)

## Public C ABI

```c
bool vive_png_file_header(const uint8_t *src, size_t length,
                          uint64_t *width, uint64_t *height);
bool vive_png_file_decode(const uint8_t *src, size_t length,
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

The supported profile excludes indexed, sub-byte, 16-bit and
animated PNG. The earlier [registered decoder port](upstream/png.md) runs in
real FFmpeg and covers its broader PNG/APNG format set.

## Reproduce pixel and refusal checks

```sh
python3 ports/ffmpeg/png_file_check.py \
  --reference .research-cache/ffmpeg/vive-png-scanlines/stock/ffmpeg \
  --fate-images .research-cache/ffmpeg/vive-png-scanlines/stock/tests/data/images \
  --cli .research-cache/ffmpeg/standalone-png/vive-ffmpeg --direct --sanitize \
  --report .research-cache/ffmpeg/png-standalone-check.json
```

The driver compares independently drawn PNGs against pinned FFmpeg, tries
malformed and out-of-profile streams, injects each host workspace refusal,
and checks exact destination bytes and scalar sentinels. It exercises the
upstream-generated FATE images that fall inside this standalone profile.
[Fixture and oracle driver](png_file_check.py).
