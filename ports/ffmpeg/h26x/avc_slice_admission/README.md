# H.264 slice admission

An H.264 packet can carry several slices or the second field of an interlaced
picture. The registered decoder calls `ff_h264_queue_decode_slice` for each
slice. With `--enable-libvive-avc-slice-admission`, Surface owns the header,
per-slice reference setup and queue decision.

- [Header parsing](header.vive) reads the macroblock address, picture type,
  PPS, frame and field numbers, picture order, entropy model and quantizer.
  It lends FFmpeg's bit reader to its reference-count, reordering, prediction
  weight and reference-marking services at their original cursor positions.
  Parser metadata uses the same field and picture-order readers.
- [Reference setup](setup.vive) checks the macroblock address, builds the
  reference lists, schedules implicit weights and direct prediction, assigns
  the slice number and publishes frame and field reference IDs for the loop
  filter. A matching long-term reference takes precedence over a short-term
  reference to the same picture buffer.
- [Queue admission](queue.vive) applies frame-discard policy, finishes pending
  fields, checks parameter-set and picture continuity, then enqueues the
  slice. It reports errors before the same writes and callbacks as FFmpeg.

The header's deblocking parameters and the loop-filter discard policy are
separate from reference setup. Enable the
[filter-control provider](../avc_filter_control/) to run those steps in
Surface. Frame allocation and frame-thread delivery retain their FFmpeg APIs.
The [public parser](../avc_parser/) recognizes packet boundaries and reports
metadata before the decoder sees the slice.

From the repository root, build the tools from the same pinned FFmpeg 8.1.1
archive. Use a scratch directory for `$out` and a local FATE sample checkout.

```sh
port=ports/ffmpeg/h26x/avc_slice_admission
python3 "$port/build.py" stock --archive "$archive" --out "$out"
python3 "$port/build.py" vive --archive "$archive" --out "$out"
python3 "$port/check.py" "$out/stock" "$out/vive" \
  ports/ffmpeg/h264_pred_streams/*.h264 \
  "$samples/h264-conformance/CABREF3_Sand_D.264" \
  "$samples/h264-conformance/CAMP_MOT_MBAFF_L30.26l"
python3 ports/ffmpeg/h26x/avc_cabac/damage_check.py "$out/stock/ffmpeg" "$out/vive/ffmpeg"
```

The private header comparison runs the same valid and damaged inputs through
the two compiled parsers and checks their status, bit position and complete
slice contexts. It also checks frame and field reference IDs, short/long
precedence and untouched storage in both byte orders. The public comparison
checks frame hashes, slice diagnostics,
discard levels, fast filtering and both frame and slice threading.
