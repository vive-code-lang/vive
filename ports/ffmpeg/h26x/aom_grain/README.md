# AOM film-grain synthesis

The HEVC and VVC software decoders call `ff_aom_apply_film_grain` to add AV1-style film grain to a decoded frame. Building FFmpeg 8.1.1 with `--enable-libvive-aom-grain` selects the Surface implementation of its synthesis template for native 8-, 9-, 10- and 12-bit grayscale and planar YUV. The companion `--enable-libvive-afgs1` option selects Surface for the parameter-set reader, retained buffers, pixel-format dispatch and unchanged-plane copies. [AFGS1 parameters](../afgs1/README.md) · [Pinned FFmpeg template](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/aom_film_grain_template.c)

For each frame, Surface generates a Gaussian luma field, filters it using the transmitted autoregression coefficients, and constructs the required chroma fields and scaling curves. Each 32-pixel block selects a patch from its plane’s grain field using the seeded AV1 generator. The pixel worker blends at overlapping boundaries, scales the noise and clips the result. The native adapter supplies FFmpeg’s plane origins and signed pitches and keeps the scratch fields on the caller’s stack. [Frame composition](compose.vive) · [Grain fields and interpolation](grain.vive) · [Pixel reconstruction](rows.vive)

From the repository root, use the pinned source archive to build the registered tools. The frame comparison compiles the original FFmpeg worker under a separate name, runs both implementations, and compares their complete source and destination buffers. Its cases exercise block edges, odd widths, independent signed row pitches, subsampling, overlap and restricted-range clipping.

```sh
python3 ports/ffmpeg/h26x/aom_grain/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/aom_grain/build.py vive --archive "$archive" --out "$build"
make -C "$build/vive" -f Makefile -f "$PWD/ports/ffmpeg/h26x/aom_grain/reconstruction.mk" aom-grain-reconstruction
"$build/vive/aom-grain-reconstruction"
python3 ports/ffmpeg/h26x/afgs1/check.py "$build/stock" "$build/vive" \
  "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit" \
  "$samples/hevc-conformance/WP_A_MAIN10_Toshiba_3.bit"
```

The stream comparison injects AFGS1 metadata before HEVC decoding. It checks the emitted frame checksums against stock and verifies that turning synthesis off changes the pixels. The VVC control in that runner checks how the pinned decoder handles a HEVC-only message. The native comparison above exercises the shared synthesis worker directly. [Implementation and data notices](NOTICE)
