# Targa and CineWave

With `--enable-libvive-targa`, FFmpeg's registered `targa` decoder and encoder and its `targa_y216` decoder use checked Surface procedures. The adapters translate FFmpeg pixel formats, borrow packet storage and frame planes, call FFmpeg's allocators and publish results.

| Codec | Surface source | Behavior |
| --- | --- | --- |
| Targa decoder | [frame](frame.vive), [pixels and palettes](decode.vive) | Indexed and grayscale 8-bit images, RGB555 at 15 or 16 bits, BGR24 and BGRA32. Raw and RLE packets support both origins, horizontal reversal and two- or four-field interleave. A packet can span rows. |
| Targa encoder | [packet owner](packet.vive), [wire writer](encode.vive) | All five registered input formats, optional RLE with FFmpeg's literal/run selection and raw fallback, native input palettes, and the Truevision footer. |
| Pinnacle TARGA CineWave | [frame](y216_frame.vive), [pixel unpacking](y216.vive) | Packed native-endian 4:2:2 input with four-pixel row alignment. The decoder writes planar 16-bit YUV, preserving the upstream bit rotation and odd-width behavior. |

The decoder preserves the pinned reader's 15-bit horizontal orientation and partial final literal behavior. For a truncated final repeat, upstream C leaves the missing bytes of its temporary pixel uninitialized. Surface fills those bytes with zero. The differential checks every supplied byte and this zero fill separately.

## Run the differential

Build the Core `nativeC` target first. From the repository root, pass the pinned FFmpeg 8.1.1 codeload archive to build the stock and Surface codec libraries and run the same public `libavcodec` caller against each.

```sh
python3 ports/ffmpeg/targa/check.py --archive /path/to/ffmpeg.tar.gz --work /tmp/vive-targa
```

For subsequent checks, reuse the two builds. An FFmpeg FATE samples directory adds the ten Targa conformance files and the top-to-bottom image.

```sh
python3 ports/ffmpeg/targa/check.py \
    --stock-build /tmp/vive-targa/stock --vive-build /tmp/vive-targa/vive \
    --fate-samples /path/to/fate-suite
```

The probe compares complete encoded packets, decoded active planes and palettes, public return values, dimensions, pixel formats, coded/raw bit depths, picture types, and diagnostics. It initializes decoder storage before each call so untouched palette entries, short literals and odd-width chroma are observable. Fixtures exercise positive and negative strides, packet boundaries, malformed headers, compressed-size fallback and the maximum encodable width. Source, samples and build products remain in the chosen scratch directory.

On the Apple M5 Max, the registered differential exited 0 for 1,949 cases, including all 11 upstream sample files. The patched FFmpeg executable also passed all 11 `make fate-targa` tests against FFmpeg's checked-in references (exit 0). A configured FFmpeg build with the image2 demuxer, framecrc muxer, rawvideo encoder, scale filter, file and pipe protocols, and `--samples=/path/to/fate-suite` can run that target directly. [Upstream Targa conformance samples](https://fate-suite.ffmpeg.org/targa-conformance/)

The decoder derives from Konstantin Shishkov's `targa.c`, the encoder and packet selection from Bobby Bingham's `targaenc.c` and `rle.c`, and CineWave from Carl Eugen Hoyos's `targa_y216dec.c`. The port preserves their LGPL-2.1-or-later license.
