# H.264 motion-compensation waits

Frame-threaded H.264 decoding must wait until each reference has produced the last row a motion vector can read. [wait.vive](wait.vive) walks macroblock and submacroblock partitions, accounts for fractional-pixel interpolation, and collects the maximum required row per list entry. It skips the current progress/field pair to avoid self-deadlock during error concealment. Frame-to-field predictions can generate two waits, issued in the same order as FFmpeg. The final synchronization call is FFmpeg's thread service.

From the repository root, point `FFMPEG_ARCHIVE` at the pinned FFmpeg 8.1.1 archive and `FATE_SAMPLES` at the upstream samples.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-avc-wait
for mode in stock vive; do
  python3 -m h26x.avc_wait.build "$mode" --core core --archive "$FFMPEG_ARCHIVE" --out "$w"
  make -C "$w/$mode" THREADS=3 THREAD_TYPE=frame SAMPLES="$FATE_SAMPLES" fate-h264
done
p=ports/ffmpeg/h26x/avc_wait
s="$w/stock"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$s" -I"$s/src" -I"$p" "$p/check.c" \
  "$w/link/libvive_avc_wait.a" "$s/libavcodec/libavcodec.a" \
  "$s/libavutil/libavutil.a" -lpthread -lm -lz -o "$w/check"
"$w/check"
```

The direct comparison observes each requested reference, row and field. The executable tests use real frame threads and compare decoded frames to upstream FATE references.
