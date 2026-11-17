# Predictive lossless JPEG

The registered MJPEG decoder sends SOF3 scans to Surface. The planar scan walks sampling units and writes the selected component into its FFmpeg plane. The packed scan reconstructs a row of native 16-bit samples, then writes BGR, alpha, reversible-color or Bayer pixels. The standalone and registered readers share all seven JPEG predictors. [Prediction](prediction.vive) · [Planar scans](planar/scan.vive) · [Packed scans](rgb.vive) · [Pixel layout](packed.vive)

FFmpeg supplies the frame buffers, Huffman residuals and restart markers. The adapter preserves field position and signed stride when lending a row. A failure while reading a component leaves the earlier samples and entropy position available to the original caller. These procedures derive from the FFmpeg predictive lossless decoder under LGPL-2.1-or-later.

The public comparison independently constructs the compressed stream and expected pixels. The packed-scan comparison exercises Bayer, alpha, field ordering, partial components, both stride directions and refusals using the original FFmpeg scan as its oracle.

```sh
python3 ports/ffmpeg/mjpeg/lossless_scan/frame_check.py \
  --stock "$BUILD/stock/ffmpeg" --vive "$BUILD/vive/ffmpeg"
python3 ports/ffmpeg/mjpeg/lossless_scan/rgb_check.py \
  --stock "$BUILD/stock" --link "$BUILD/link" --work "$WORK/lossless-rgb"
```
