# RealVideo and Sorenson inverse transforms

RealVideo 3/4 and Sorenson Video 3 use the same four-point integer butterfly. [transform.vive](transform.vive) applies it across each axis. The codecs choose their coefficient scaling, rounding, and destination layout. Both reconstruction paths add to existing pixels with saturation and clear the consumed coefficients.

The registered RealVideo DSP context uses the four Surface workers for full and DC-only transforms. The SVQ3 decoder uses the other two workers for luma DC dequantization and for adding residual pixels. The adapter supplies bounded four-row pixel views, native-endian coefficient arrays, and a 64-byte scratch tile.

With the pinned FFmpeg 8.1.1 archive in `ARCHIVE` and a scratch directory in `OUT`, run:

```sh
P=ports/ffmpeg/rv34_transform
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40 fate-svq3
```

The direct comparison covers full-range signed coefficients, clipping, sparsity, all 32 quantizers, each Sorenson DC mode, and backwards rows. The FATE targets exercise both transform families through their public decoders and include the SVQ3 watermark stream.
