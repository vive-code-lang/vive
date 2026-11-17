# H.264 and SVQ3 intra prediction modes

`--enable-libvive-intra-modes` runs both shared intra-mode admission helpers in [modes.vive](modes.vive). The 4×4 helper updates the edge of the decoder's prediction cache in order. A missing neighbor can change a DC mode or invalidate a requested prediction after earlier entries have changed. The block helper selects the luma or chroma mode, including half-available left edges in MBAFF frames. Pixel reconstruction consumes the selected mode separately.

From the repository root, point `FFMPEG_ARCHIVE` at the pinned FFmpeg 8.1.1 source archive and `FATE_SAMPLES` at the upstream sample directory.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-h264-intra
for mode in stock vive; do
  python3 -m h26x.intra_modes.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-svq3-1 fate-svq3-watermark \
    fate-h264-conformance-cabref3_sand_d fate-h264-conformance-frext-frext_mmco4_sony_b
done
p=ports/ffmpeg/h26x/intra_modes
s="$w/stock"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$s" -I"$s/src" -I"$p" "$p/check.c" \
  "$w/link/libvive_intra_modes.a" "$s/libavcodec/libavcodec.a" \
  "$s/libavutil/libavutil.a" -lpthread -lm -lz -o "$w/check"
"$w/check"
```

The direct comparison covers every combination of availability bits used by the two helpers and compares return values, partial cache updates and error messages.
