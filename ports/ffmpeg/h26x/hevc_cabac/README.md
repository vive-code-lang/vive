# CABAC decoding

[The binary arithmetic decoder](arithmetic.vive) initializes the interval and reads context-coded, bypass and terminating bins. The H.264 and HEVC model uses a 64-state table and four interval classes. VVC estimates the same interval from two adapting probabilities. All three use the same interval split, normalization and byte refill. A bypass field or a truncated unary prefix runs as a single Surface call. The byte view includes FFmpeg’s guaranteed input padding. The cursor can reach one byte past an odd-length input before safe reading holds it there. The FFmpeg ABI also preserves its AArch64 inline reader’s end-of-buffer behavior when an AVC caller explicitly requests unchecked reading.

[HEVC syntax](syntax.vive) uses the same arithmetic state for motion differences, partition and reference selection, adjacent-block contexts, QP deltas and SAO syntax. [Probability initialization](initial.vive) derives the 199 per-slice contexts from the slice type and quantizer. [Tile and wavefront entry](entry.vive) orders stream restarts, termination and saved-context transfer, including failed restarts. The FFmpeg boundary supplies its CABAC struct, tile IDs, frame tables and log callback. Coefficient reconstruction has its own provider.

From the repository root, use the pinned FFmpeg 8.1.1 archive and a scratch build directory.

```sh
P=ports/ffmpeg/h26x/hevc_cabac
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$OUT/src-stock/libavcodec" -I"$P" \
   "$P/check.c" "$OUT/stock/libavcodec/libavcodec.a" "$OUT/stock/libavutil/libavutil.a" \
   "$OUT/link/libvive_hevc_cabac.a" -lm -o "$OUT/check"
"$OUT/check"
```

Run `python3 "$P/tests/common.py" "$OUT/stock" "$OUT/vive"` to compare the actual AVC, HEVC and VVC entry points under both cursor modes. The direct comparison uses stock CABAC for the independent result. It compares the decoded value, arithmetic registers, probability state and byte position after every operation, including invalid starts, odd addresses and end-of-input refills. Run the configured `fate-h264`, `fate-hevc` and `fate-vvc` targets with the FATE media corpus to exercise the registered decoders.
