# Checked PNG scanlines in FFmpeg 8.1.1

The opt-in build runs `png_unfilter` on each ordinary PNG/APNG row and
`png_unfilter_inplace` on each decoded Adam7 pass row. Both are checked Vive
procedures. They reconstruct None, Sub, Up, Average and Paeth at 1, 2, 3, 4, 6
or 8 bytes per pixel. Structures with sub-byte samples use a one-byte filter
stride, including palette and grayscale images. The first ordinary row uses
an empty previous view. For Adam7, FFmpeg clears its previous-row buffer
between passes. The in-place procedure reads the old upper and upper-left bytes
before replacing them, removing the separate scratch row that stock FFmpeg
swaps after each decoded pass row.

FFmpeg retains the parser, chunk processing, zlib decompression, Adam7 scatter,
palette and transparency handling, colorspace conversion, APNG composition and
PNG encoder. The upstream helper used by LSCR stays in C. Both builds explicitly
enable and link system zlib. Only the checked build links `libvive_png` and
selects `--enable-libvive-png --enable-version3`. Patch context retains
FFmpeg’s copyright and license. See [upstream notices](licenses/) and the
[Vive license](../../../LICENSE).

## Reproduce

From the repository root with the Core `nativeC` executable built and system
zlib headers installed, run:

```sh
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/upstream/png_build.py
python3 ports/ffmpeg/upstream/png_build.py --mode vive --sanitize \
  --out .research-cache/ffmpeg/vive-png-sanitized
python3 ports/ffmpeg/upstream/png_upstream_check.py \
  --sanitized-build .research-cache/ffmpeg/vive-png-sanitized/vive \
  --report ports/ffmpeg/results/png/scanlines.json
```

The first command obtains the pinned archive and builds the shared stock
reference. When the archive already exists, start with `png_build.py`. That
script builds matched stock and checked PNG configurations. The result records
the FATE exit receipts, imported symbols, linked libraries, per-fixture decoded
byte counts, traced calls and refusal controls. Generated images stay in the
build cache or test temporary directory. [Full macOS arm64 result](../results/png/scanlines.json).

* All three upstream FATE targets passed in the stock, checked and ASan/UBSan
  checked builds: `fate-lavf-png`, `fate-lavf-gray16be.png` and
  `fate-lavf-rgb48be.png`. The 39 generated frames cross-decoded to 31,629,312
  matching RGBA64 bytes. Their stock and checked compressed files also match.
* 41 independent PNG/APNG streams decoded to their original pixels on each
  build. They cover all 15 legal color/depth pairs, skipped Adam7 passes in
  tiny images, transparent palette and truecolor pixels and two-frame APNG
  with a subrectangle. The trace recorded exactly 352 ordinary and 672 Adam7
  calls. Both exercised all five filters and all six byte strides. The trace
  suppresses FFmpeg's preliminary stream probe to count each decoded row once.
* 479 direct calls include 17 refusals preserving the destination and result
  sentinel. For each registered path, replacing the export with a refusal or
  a short successful count caused FFmpeg to return an error without emitting a
  frame. An unknown wire filter of 5 was also refused on both checked paths.
  The original FFmpeg decoder emitted 180 output bytes for each invalid test
  image. The [PNG filter specification](https://www.w3.org/TR/png-3/#9Filters)
  assigns only filter types 0 through 4.
