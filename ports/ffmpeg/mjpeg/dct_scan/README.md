# MJPEG DCT scan decoding

The registered decoder visits each minimum coded unit, then each component and block within it. Surface copies unchanged MXPEG blocks from their reference with [HpelDSP](../../hpel/predict.vive), reads sequential coefficients, and starts or refines progressive coefficients. It also chooses which decoded blocks are visible, computes the field and low-resolution offsets, and normalizes stored samples to the pixel depth. [Scan driver](scan.vive) · [Restart intervals and sample shifts](block.vive)

The progressive AC driver tracks the EOB run across blocks and clears it at restarts. Final reconstruction visits each coded plane with its own sampling factors and warns for incomplete coefficient bands. FFmpeg owns the coefficient and frame buffers and supplies the selected IDCT, entropy cursor, and hardware dispatch interfaces. [Progressive AC scans](ac/scan.vive) · [Coefficient readers](../coefficients)

Use a configured stock and checked FFmpeg 8.1.1 product to compare public decodes. The THP stream exercises aligned restarts. The MXPEG file exercises reference copies. The MOV files carry MJPEG-B and Media 100 packets.

```sh
python3 ports/ffmpeg/mjpeg/dct_scan/media_check.py \
  --stock "$BUILD/stock/ffmpeg" --vive "$BUILD/vive/ffmpeg" \
  "$FATE/mxpeg/m1.mxg" "$FATE/thp/pikmin2-opening1-partial.thp" \
  "$FATE/mjpegb/mjpegb_part.mov" "$FATE/mjpegb/media100.mov" \
  "$FATE/mjpeg/mjpeg_field_order.avi"
```
