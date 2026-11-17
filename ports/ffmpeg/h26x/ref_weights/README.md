# H.264 reference counts and prediction weights

`--enable-libvive-ref-weights` routes the shared H.264 decoder and parser helpers through [reference.vive](reference.vive). Surface reads flags and Exp-Golomb values from the padded input, selects active references, and duplicates frame weights for field prediction. The adapter commits the final bit position on both acceptance and refusal. The decoder sees each weight written before a malformed coefficient rejects a slice.

Build the pinned FFmpeg 8.1.1 sources with the following commands from the repository root. Set `FFMPEG_ARCHIVE` to the source archive and `FATE_SAMPLES` to the FATE sample directory.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-h264-weights
for mode in stock vive; do
  python3 -m h26x.ref_weights.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-h264-conformance-cawp1_toshiba_e \
    fate-h264-conformance-cawp5_toshiba_e fate-h264-conformance-cabref3_sand_d \
    fate-h264-conformance-frext-frext_mmco4_sony_b
done
p=ports/ffmpeg/h26x/ref_weights
s="$w/stock"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$s" -I"$s/src" -I"$p" -I"$p/.." "$p/check.c" \
  "$w/link/libvive_ref_weights.a" "$s/libavcodec/libavcodec.a" \
  "$s/libavutil/libavutil.a" -lpthread -lm -lz -o "$w/check"
"$w/check"
```

The direct comparison checks the full prediction-weight structure, including untouched entries, error status, consumed bits and the diagnostic text.
