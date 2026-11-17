# H.264 CAVLC macroblocks

The registered decoder reads skip runs, field flags, macroblock types and PCM samples in Surface. It dispatches intra or inter prediction, publishes successful inter motion, then decodes the coded-block pattern, quantizer and coefficients. The cursor and preceding cache writes remain observable when a later field is refused. [Macroblock driver](macroblock.vive) · [Intra prediction](../avc_cavlc_intra/) · [Inter prediction](../avc_cavlc_inter/) · [Residual scheduling](../avc_cavlc_residual/) · [Coefficient decoder](../../h264_entropy/)

The group builder installs those providers in the same H.264 decoder. From the repository root, set `ARCHIVE` to the pinned FFmpeg 8.1.1 source archive, `OUT` to a scratch directory, and `SAMPLES` to the upstream FATE corpus.

```sh
P=ports/ffmpeg/h26x/avc_cavlc
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
make -C "$OUT/vive" fate-h264 SAMPLES="$SAMPLES"
```

The public comparison verifies literal PCM pixels, a skipped picture, the decoded prefix on truncated PCM input, the reported error and the process status. The component checks cover cache contents, coefficient writes and state after a refusal.
