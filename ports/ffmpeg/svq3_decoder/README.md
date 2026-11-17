# Sorenson Video 3 residual decoding

[residual.vive](residual.vive) reads signed run/level coefficients, decodes the compact tables and escape values, and writes the selected luma or chroma scan. The two halves of a dual-scan block terminate separately. A malformed run preserves the consumed packet state and coefficients written before the error.

```sh
P=ports/ffmpeg/svq3_decoder
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-svq3
```

The direct comparison checks all four scans, initial coefficient offsets, incomplete codes, and the complete indexed or cached FFmpeg reader state.
