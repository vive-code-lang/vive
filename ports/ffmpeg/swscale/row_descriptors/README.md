# Swscale row descriptors

FFmpeg's separable scaler first unpacks or filters input rows into a ring
buffer. Each output row then consumes the source lines and coefficients
selected for its luma and chroma planes. Enable `--enable-libvive-sws-rows`
to run these descriptor callbacks through Surface in `libswscale/hscale.c`
and `libswscale/vscale.c`.

[Horizontal execution](horizontal.vive) manages per-plane slice origins and
heights, chooses fast or filtered sampling, and converts the range after
filtering. Luma, alpha and chroma can have different origins. Packed and
planar input readers receive their original row and palette arguments.

[Vertical execution](vertical.vive) binds the supplied raw output callbacks,
clips the first contributing line, and locates the filter row. It handles
planar and interleaved chroma, packed one- and two-tap interpolation,
general filters and independent destination planes. A two-tap specialized
callback requires a convex Q12 interpolation on every participating axis.
Rows with other coefficients use the general callback. Packed bilinear
callbacks receive the same updated MMX coefficients as upstream.

The C adapters expose FFmpeg-owned storage, allocate the private callback
contexts and call through their typed function pointers. The public
context, slice and frame APIs keep their existing layout. Run the
differential against separate FFmpeg 8.1.1 builds:

```sh
python3 ports/ffmpeg/swscale/row_descriptors/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The frame cases exercise both `sws_scale` and `sws_scale_frame`. Two
callback probes mark every plane and row so the comparison also covers
source selection, destination windows, dither offsets, callback ordering
and the handling of ineligible bilinear weights.
