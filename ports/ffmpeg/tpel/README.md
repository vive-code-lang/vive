# Third-pixel prediction

[predict.vive](predict.vive) implements the nine fractional positions of FFmpeg’s `TpelDSPContext` for both overwrite and averaging. Sorenson Video 3 uses these callbacks for luma and chroma. Its diagonal weights sum to twelve and use the four neighboring samples.

Run `python3 ports/ffmpeg/tpel/build.py vive --archive "$ARCHIVE" --out "$OUT"` and `python3 ports/ffmpeg/tpel/check.py "$STOCK" "$OUT/vive" "$OUT/link"`. The comparison invokes both registered tables with guarded source and destination rows, varied shapes and both stride directions. `fate-svq3-1` and `fate-svq3-watermark` exercise the decoder through FFmpeg.
