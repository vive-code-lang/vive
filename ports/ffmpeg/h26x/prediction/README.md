# Shared spatial prediction

H.264, SVQ3, RealVideo 3/4 and VP7/VP8 obtain their spatial predictors from FFmpeg's H264PredContext. The registered table installs the checked workers for every input codec. SVQ3 and RealVideo use different rounding rules for plane gradients. RealVideo also filters directional blocks with a lower-left edge that can be missing. VP7/VP8 use smoothed directional edges, true motion and the 127/129 boundary constants. [Codec-specific predictors](codecs.vive) · [Plane gradients](plane.vive) · [Shared H.264 modes](../../h264_pred.vive)

Build both configurations with the same FFmpeg 8.1.1 source archive. The direct check compares each original table entry and whole allocation on positive and negative strides, including a separate right edge, an adjacent edge and an edge overlapping the output. The FATE targets run the registered decoders.

```sh
B=ports/ffmpeg/upstream/h264_pred_build.py
python3 "$B" stock --all-consumers --out "$OUT" --archive "$ARCHIVE"
python3 "$B" vive --all-consumers --out "$OUT" --archive "$ARCHIVE"
python3 ports/ffmpeg/h26x/prediction/check.py "$OUT/stock" "$OUT/vive"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-h264 fate-svq3 fate-rv30 fate-rv40 fate-vp7 fate-vp8
```
