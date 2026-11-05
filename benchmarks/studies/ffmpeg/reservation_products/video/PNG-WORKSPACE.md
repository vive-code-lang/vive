# Standalone PNG encoder workspace

The original PNG encoder allocated `3 * stride + 1` bytes for the prior row, current row and filtered scanline. Its allocator hook saved the actual allocation request, required exclusive residence and verified release. The two multi-IDAT tests use the same 257×91 RGBA image, Python random seed 20261026 and Paeth filtering. Both row orders have a 1,028-byte stride. The observed 3,085 bytes cover the adapter's allocation. zlib uses its own allocator. [Historical checker and hook at 46e7f1c01](https://github.com/vive-code-lang/vive/blob/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/png_encode_check.py) · [Adapter allocation](https://github.com/vive-code-lang/vive/blob/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/png_output.c)

A fresh ordinary and Adam7 encode through each frozen Core issuer reproduced all four 3,085-byte requests. The original checker compared complete scanlines, PNG chunk structure and decoded pixels against a freshly built FFmpeg n8.1.1 reference. [Replay](png_workspace.py) · [Four observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/video/results/png-encoder-workspace.json.gz)

```sh
./benchmarks/bench study ffmpeg-png-encoder-workspace --repo . --before-core "$BEFORE_CORE" --after-core "$AFTER_CORE" --reference "$FFMPEG" --cc clang-18 --artifacts "$OUT"
```
