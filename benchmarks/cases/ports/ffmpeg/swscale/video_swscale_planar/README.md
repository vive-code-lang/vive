# Planar swscale bands

From the repository root, run `./benchmarks/bench check 'swscale-planar-*'` to check all three shapes or `./benchmarks/bench run swscale-planar-yuv420-rgb0-direct` to time the direct stores. Each call writes 192 pixels into caller storage using limited-range BT.601. The clock covers one conversion of a preallocated band. The driver checks every active byte and the returned extent against a stock FFmpeg capture before timing. [Oracle and replay](../video_swscale_common/README.md)

The default `swscale-planar-yuv420-rgb0` converts a 16×12 YUV420P frame through the integer lookup path. The inverse `swscale-planar-bgr24-yuv420` converts a 16×12 BGR24 frame to three planes with FFmpeg's two-by-two chroma average. [Forward source](../../../../../../ports/ffmpeg/swscale/planar.vive) · [Inverse source](../../../../../../ports/ffmpeg/swscale/planar_inverse.vive)

`swscale-planar-yuv420-rgb0-direct` views the same 288 planar bytes as two 96-pixel rows that share one chroma row. It calls `sws_yuv_matrix` and `sws_direct_rgb` with FFmpeg's AArch64 fixed-point arithmetic on every host. The separate entry keeps the frame dispatch specialized for the lookup case. Each pixel produces adjacent R, G, B and 255 bytes. The long rows exercise interleaved stores across multiple vector groups. [Direct row](../../../../../../ports/ffmpeg/swscale/direct_rgb.vive) · [Full-frame study](../../../../../../ports/ffmpeg/swscale/planar.md)

To reproduce the direct golden, run stock FFmpeg 8.1.1 with NEON enabled from this directory on AArch64. The capture was made on Apple M5 Max.

```sh
ffmpeg -v error -f rawvideo -pixel_format yuv420p -video_size 96x2 \
  -colorspace smpte170m -color_range tv -i yuv420-rgb0.input \
  -frames:v 1 -pix_fmt rgb0 -f rawvideo /tmp/yuv420-rgb0-direct.stock
cmp /tmp/yuv420-rgb0-direct.stock yuv420-rgb0-direct.stock
```
