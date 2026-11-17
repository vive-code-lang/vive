# H.264 motion-vector prediction

[predict.vive](predict.vive) predicts a motion vector from the left, top and diagonal blocks. Both entropy decoders use it. It handles single reference matches, the component-wise signed median and the preferred neighbors for horizontal and vertical partitions. The P-skip worker reads from the neighboring picture blocks, so a skipped macroblock can avoid a full prediction-cache fill.

A mixed frame/field neighbor can supply its diagonal from the picture. The worker converts its signed vector and reference index into the current block's units and leaves the resulting scratch vector in the slice cache. The adapter lends FFmpeg's arrays. Both workers read and write native 16-bit components in the selected byte order.

The upstream feature is `avc-mvpred`. For the isolated differential, use the configured stock build of pinned FFmpeg 8.1.1 and run from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
OUT=/tmp/vive-avc-mvpred
python3 -m h26x.avc_mvpred.build --no-local-exports "$OUT"
make -s -C "$STOCK" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" \
  CHECK_SOURCE="$PWD/ports/ffmpeg/h26x/avc_mvpred/check.c" \
  CHECK_LIB="$OUT/libvive_avc_mvpred.a" CHECK_OUT="$OUT/compare" "$OUT/compare"
"$OUT/compare"
```

Each case checks both output components and the complete motion and reference caches against the original predictors.
