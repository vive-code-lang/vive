# Sorenson Video 3 packet and frame decoding

[headers.vive](headers.vive) reads the QuickTime SEQH configuration, slice envelopes and slice headers. It restores the rotated slice prefix before applying the optional watermark key. Sequence parsing also selects the picture dimensions, motion precision, picture delay and dequantization table.

[start.vive](start.vive) lays out frame, motion and prediction storage. [frame.vive](frame.vive) rotates reference pictures, schedules macroblock rows, enforces B-picture numbering, and drains the delayed picture. The original registered FFmpeg decoder invokes these paths. The adapter uses FFmpeg’s frame, allocation, checksum and diagnostic APIs. Watermarked streams use FFmpeg’s configured zlib support to expand the embedded logo.

```sh
P=ports/ffmpeg/svq3_stream
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" "$SAMPLES"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-svq3-1 fate-svq3-watermark
```

Pass `--without-zlib` to both build commands and the API comparison to exercise the decoder’s unsupported-watermark return on systems built without zlib.

The API comparison records decoder setup, packet and drain status, frame flags, plane checksums and PTS. It covers missing and corrupt configuration, the watermark, invalid slice lengths and types, post-error recovery, flush, missing references and discard levels.
