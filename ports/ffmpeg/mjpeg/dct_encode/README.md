# MJPEG and AMV encoding

FFmpeg's registered MJPEG and AMV encoders call these Surface procedures after the generic MPEG encoder has transformed and quantized a macroblock. Both Huffman strategies visit the same coefficients in the same order. The default strategy writes codes immediately. The optimal strategy records symbols, builds four length-limited tables, then replays the records through FFmpeg's bit writer. [Coefficient stream](coefficients.vive) · [Table construction](huffman.vive)

Surface also selects and initializes the strategy, computes trellis costs, coordinates restart markers, and chooses AMV's flipped plane views. FFmpeg provides frame references, quantization, rate control, storage, threading, and its shared JPEG marker-writing API. [Encoder callbacks](encoder.vive) · [Native bindings](jdct_registered.h)

If the entropy buffer cannot grow, the encoder returns the allocation error. The accompanying change carries the slice worker's result through FFmpeg's MPEG encoder so the public caller receives the error before it receives a packet. [Slice error propagation](slice-errors.patch)

The package-merge solver accepts a code-length limit. The JPEG encoder uses 16. FFmpeg’s original `fate-libavcodec-huffman` case also calls it with a shorter bound and explicit zero-weight symbols, then independently checks the resulting prefix lengths.

Run the public comparisons against configured stock and Surface builds of FFmpeg 8.1.1.

```sh
python3 ports/ffmpeg/mjpeg/dct_encode/check.py \
  --stock "$build/stock/ffmpeg" --checked "$build/vive/ffmpeg"
python3 ports/ffmpeg/mjpeg/dct_encode/public.py \
  --stock "$build/stock" --vive "$build/vive" --work "$work/encoder-client"
```

The command comparison checks packet bytes and diagnostics. The library client exercises color-range queries, negative-stride input, retained frame references, packet timing and rejected configurations. It also compares the registered optimal-table builder with the original FFmpeg object for sparse, tied and skewed symbol frequencies.
