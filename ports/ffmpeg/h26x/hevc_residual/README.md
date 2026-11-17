# HEVC residual coding

[residual.vive](residual.vive) decodes the transform-skip and residual DPCM syntax, the last significant position and every coefficient group. [groups.vive](groups.vive) models significance contexts, absolute levels, sign hiding and persistent Rice statistics. Signed levels and raster positions feed the [inverse quantizer](../hevc_quant/quant.vive). [transform.vive](transform.vive) chooses the reconstruction step and calls the same [checked transforms](../hevc_dsp/transform.vive) used by the decoder's DSP table. The decoder then applies cross-component prediction where signaled and adds the result through its registered DSP callback.

The adapter projects the FFmpeg CABAC cursor and probability state, forwards diagnostics to FFmpeg's logger, and exposes the coefficient and picture buffers. It uses the public worker boundaries of the quantization and cross-component providers. An independent build includes those same workers so the residual path can be tested in isolation.

Set `ARCHIVE` to the pinned FFmpeg 8.1.1 archive and `OUT` to a scratch directory. Run from the repository root.

```sh
P=ports/ffmpeg/h26x/hevc_residual
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$OUT/src-stock/libavcodec" \
  -I"$OUT/link" "$P/check.c" "$OUT/link/libvive_hevc_residual.a" \
  "$OUT/stock/libavcodec/libavcodec.a" "$OUT/stock/libavutil/libavutil.a" -lm -o "$OUT/check"
"$OUT/check"
```

The differential compares the actual stock residual callback with the Surface path after each block. It compares the CABAC registers and byte cursor, probability and Rice state, malformed-prefix diagnostics, every reconstructed coefficient and the padded destination plane. For conformance against independently published picture checksums, run the configured `fate-hevc-conformance-*` targets from the checked build directory with the upstream FATE samples.
