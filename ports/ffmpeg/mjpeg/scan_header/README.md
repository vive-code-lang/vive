# JPEG scan headers

The start-of-scan reader binds wire component IDs to the frame's quantization and sampling data, checks the Huffman table selectors, computes the coded-unit grid, and dispatches the scan. JPEG-LS, predictive JPEG and sequential and progressive DCT scans use the same entry point. MJPEG-B padding and the Metasoft chroma swap are handled at this layer. [Surface reader](scan.vive)

FFmpeg owns the codec context and optional hardware decoder. For hardware, Surface locates the escaped data, including embedded restart markers. The adapter lends that exact range to FFmpeg's selected `decode_slice` callback. [FFmpeg bindings](sos_adapter.h)

The checker supplies a recording hardware callback and compares its delivered bytes, return status, cursor, component bindings, scan dimensions and diagnostic order. CPU reconstruction is exercised by the [DCT](../dct_scan/README.md), [predictive JPEG](../lossless_scan/README.md) and [JPEG-LS](../jpegls_decode/README.md) checks.

```sh
python3 ports/ffmpeg/mjpeg/scan_header/check.py \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$WORK/sos"
```
