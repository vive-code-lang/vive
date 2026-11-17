# Sorenson Video 1 decoder

[frame.vive](frame.vive) owns frame admission, reference lifetime and traversal of the YUV410P planes. [header.vive](header.vive) reads frame dimensions, temporal references and embedded messages and handles rotated-header packets. [vector.vive](vector.vive) decodes the tree of multistage vector-quantized blocks. [motion.vive](motion.vive) reconstructs one-vector and four-vector inter blocks through the shared half-pixel predictor. [tables.vive](tables.vive) constructs the sixteen decoder tables from FFmpeg’s published codewords.

The registered `ff_svq1_decoder` keeps FFmpeg’s frame, packet and allocation interfaces. The immutable codebooks remain in the pinned codec data. Build both executables and compare them with the original FATE fixtures.

```sh
P=ports/ffmpeg/svq1_decoder
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
python3 "$P/packets.py" "$OUT/stock" "$OUT/vive" "$SAMPLES"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-svq1 fate-svq1-headerswap
```

The native comparison checks every VLC cell, motion-vector updates, decoded pixels, partial writes on invalid input and the exact reader state for all four FFmpeg bit-reader layouts. The public packet comparison checks held frames and packets, resolution changes, damaged headers, missing references, discard modes, flushing and allocator refusal.
