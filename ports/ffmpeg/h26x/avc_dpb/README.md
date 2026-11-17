# H.264 decoded-picture buffer

`--enable-libvive-avc-dpb` replaces the reference-picture implementation in FFmpeg 8.1.1's `libavcodec/h264_refs.c`. Both the CABAC and CAVLC decoders use it. FFmpeg owns the video frames and exposes its bit-reader cursor, buffer references and logger at the native boundary.

- [Syntax](syntax.vive) reads slice reference-list modifications and memory-management control operations. It preserves partially decoded commands and the read cursor on failure.
- [Initial lists](lists.vive) orders short- and long-term pictures, projects fields from frames, and constructs MBAFF references. [Reordering](reorder.vive) applies explicit commands and substitutes references for missing fields or gray gap frames.
- [Marking](marking.vive) applies decoded commands, including the sliding window and field-pair rules. [Storage](store.vive) retains pictures queued for display after their final reference field is released. Flushing preserves an error-concealment reference when FFmpeg needs one.

Set `FFMPEG_ARCHIVE` to the pinned source archive and `FATE_SAMPLES` to the upstream sample directory. Run from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-h264-dpb
for mode in stock vive; do
  python3 -m h26x.avc_dpb.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-h264
done
python3 -m h26x.avc_dpb.check "$w/stock" "$w/link/libvive_avc_dpb.a"
```

The executable tests compare decoded frames to the upstream references. The direct probes also compare field strides, frame-storage identities, partial writes, bit positions, diagnostics, and the state left by rejected commands and flushes.
