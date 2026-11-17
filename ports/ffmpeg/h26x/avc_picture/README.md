# H.264 picture lifetime and field completion

`--enable-libvive-avc-picture` makes FFmpeg's H.264 decoder call [picture.vive](picture.vive) to retain, replace and release pictures. The same worker handles both transfers. Replacing an empty source releases the destination. A failed frame or grain reference unwinds the references the destination holds at that point.

The [ABI adapter](avc_picture_adapter.h) describes which ordinary fields transfer between pictures and which aliases an error-concealment view borrows. Surface copies those fields and leaves each destination's frame shells and private picture ID in place. FFmpeg supplies its counted buffers, frame-thread operations, hardware callback and H.274 film-grain service. Surface decides when to call them, which errors propagate, and when to publish field progress.

Build from the repository root with the pinned FFmpeg 8.1.1 archive and upstream FATE samples.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-avc-picture
for mode in stock vive; do
  python3 -m h26x.avc_picture.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-h264
done
p=ports/ffmpeg/h26x/avc_picture
s="$w/stock"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$s" -I"$s/src" -I"$p" "$p/check.c" \
  "$w/link/libvive_avc_picture.a" "$s/libavcodec/libavcodec.a" \
  "$s/libavutil/libavutil.a" -lpthread -lm -lz -o "$w/check"
"$w/check"
```

The direct test compares the same live FFmpeg frame and reference-counted buffers on both paths, including allocation failures, self-replacement and grain from a preceding picture. Its field-end cases compare POC history, callback order, diagnostics and status after successful and failed services. The FATE targets exercise the registered code on decoded streams.
