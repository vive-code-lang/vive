# Registered JPEG-LS decoder

The Surface procedures derive from FFmpeg's JPEG-LS decoder by Michael Niedermayer and Konstantin Shishkov and carry its LGPL-2.1-or-later license.

FFmpeg's `jpegls` decoder uses the shared MJPEG code to allocate an AVFrame and locate each scan. Its two JPEG-LS entry points dispatch to Surface. The LSE reader handles preset coding parameters and palette updates. The picture decoder reconstructs separate planes, interleaved lines and interleaved RGB samples, then applies color and point transforms. [FFmpeg registration](ffmpeg.patch) · [Extension markers](lse/marker.vive) · [Picture decoding](picture.vive)

The picture decoder selects the reference row, handles row restarts, and tracks the left neighbor across components. Both row implementations share gradient quantization, prediction and run exponents. The entropy reader follows the configured FFmpeg bit-reader mode, including its cursor movement on truncated input. The C adapters project frame data and state, invoke FFmpeg diagnostics, and return the public status codes. [Line reconstruction](rows/line.vive) · [Sample reconstruction](../jpegls_sample/sample.vive) · [Entropy decoding](entropy/code.vive) · [Adaptive contexts](entropy/context.vive) · [Transforms](output.vive)

Use the checked media build for the registered decoder. Its `jpegls-decode` feature uses the JPEG-LS state, Golomb and RGB sample providers. The registered encoder shares prediction and adaptation, then writes the compressed packet in Surface. [Encoder](../jpegls_encode/README.md)

Compare two built products with the six official JPEG-LS FATE samples and the CharLS 2.4.2 conformance images. The marker test compares statuses, cursors, log observations, parameters and every palette entry. The transform test exercises the public decoder with modified APP8 and scan parameters.

```sh
python3 ports/ffmpeg/mjpeg/jpegls_decode/lse/check.py \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$WORK/lse"
python3 ports/ffmpeg/mjpeg/jpegls_decode/output_check.py \
  --stock "$BUILD/stock/ffmpeg" --vive "$BUILD/vive/ffmpeg" \
  "$CHARLS/test/conformance/t8c0e0.jls" "$CHARLS/test/conformance/t8c1e0.jls" \
  "$CHARLS/test/conformance/t16e0.jls"
make -C "$BUILD/vive" fate-jpegls SAMPLES="$FATE" TARGET_SAMPLES="$FATE"
```

The CharLS comparison also checks the four RGB sample-interleaved files refused by the original FFmpeg 8.1.1 decoder. Its checks cover generated 4- and 8-bit pictures, near-lossless samples, restart intervals and truncated scans. [CharLS and FFmpeg comparison](../jpegls_sample/check.py)
