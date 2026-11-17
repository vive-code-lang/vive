# AVC slice setup

With `--enable-libvive-avc-slice-setup`, the H.264 decoder builds its coefficient scans and implicit B-slice weights in Surface. The scans reuse the AVC parameter-set zigzag tables. Field order, CAVLC subblock interleaving, transposition for the inverse transform, and the lossless QP-zero tables live in [scans.vive](scans.vive). [implicit.vive](implicit.vive) uses the same signed picture-order calculation as the direct-motion predictor, then applies the implicit weight interval and the long-term-reference rules. [FFmpeg 8.1.1 implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_slice.c#L683)

Build the stock and registered variants from the same source archive. The differential compiles the stock private procedures with FFmpeg’s native headers and compares the complete tables, including fields that must retain their prior values.

```sh
provider=ports/ffmpeg/h26x/avc_slice_setup
out=/tmp/vive-avc-slice-setup
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
make -C "$out/stock" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" avc-slice-setup-check \
  CHECK_OUT=avc-slice-setup-check CHECK_SOURCE="$PWD/$provider/setup_check.c" \
  CHECK_LIB="$out/link/libvive_avc_slice_setup.a"
"$out/stock/avc-slice-setup-check"
```
