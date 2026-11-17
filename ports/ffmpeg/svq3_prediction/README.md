# Sorenson Video 3 prediction

[motion.vive](motion.vive) decodes motion-vector differences, predicts vectors from neighboring blocks or a reference frame, maps them to full-, half- or third-pixel positions, and updates both the prediction cache and the output frame’s vectors. The same plane projection serves ordinary and skipped macroblocks. [reconstruct.vive](reconstruct.vive) orders intra prediction, luma and chroma DC transforms, and residual additions. FFmpeg exposes the reference planes and dispatches the requested DSP callbacks.

```sh
P=ports/ffmpeg/svq3_prediction
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$STOCK" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-svq3-1 fate-svq3-watermark
```

The differential compares all three planes, vector lists and caches, partial writes on invalid bitstreams, and the exact bit-reader state for each of FFmpeg’s four reader layouts. It also checks reconstructed coefficient buffers across intra and inter blocks and all quantizers.
