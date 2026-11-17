# Shared VP5 and VP6 decoder

The registered VP5, VP6, VP6F and VP6A decoders share this frame implementation. The codec-specific modules supply header, coefficient and vector callbacks.

- [Frame intake](intake.vive) validates the packed VP6A color and alpha partitions, negotiates the picture size and acquires storage. [Frame publication](frame.vive) commits the picture references after both planes finish. A failed secondary plane restores the adaptive models and releases its pending picture.
- [The plane worker](plane.vive) walks the macroblock grid, applies interlacing and drives error concealment. [Motion](motion.vive) decodes macroblock and four-vector modes, predicts neighboring vectors and reconstructs per-block DC. [Rendering](render.vive) selects reference planes, edge windows, loop filtering, half-pixel interpolation and inverse transforms.
- [Context setup](context.vive) initializes scan order and frame ownership. [Dequantization](dequant.vive) rebuilds the signed loop-filter lookup on quantizer changes. The native DSP also reads two or four packed values after the 256 scalar entries. The registered context reserves the complete table on either ABI.

The small native headers adapt FFmpeg frame references, range readers, thread dispatch and platform DSP function tables. To exercise the registered public library, build stock and checked FFmpeg 8.1.1 with the AVI, EA, FLV and MOV demuxers, then run:

```sh
python3 ports/ffmpeg/vp56/check.py --stock "$STOCK" --vive "$CHECKED" --samples "$FATE_SAMPLES" --work "$OUT"
make -C "$CHECKED" SAMPLES="$FATE_SAMPLES" fate-vp5 fate-vp6
```

The Python check compares full decoded planes, reference lifetime after close, per-packet return values and visible dimensions. Pass `--repaired "$NATIVE_RECOVERY"` to exercise failure and retry paths against the independent native recovery changes under `benchmarks/studies/ffmpeg/reservation_products/video/vp56-vector/source/ports/ffmpeg/vp56/resize`. Apply `retry.patch`, `reference.patch`, `intake.patch` and `model-start.patch` to stock in that order. Healthy streams use unmodified stock.
