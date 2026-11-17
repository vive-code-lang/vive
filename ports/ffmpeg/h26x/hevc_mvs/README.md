# HEVC motion-vector prediction

The `hevc-mvs` provider replaces the three callbacks in FFmpeg 8.1.1's
`libavcodec/hevc/mvs.c`. They compute prediction-unit neighbour availability,
derive a complete merge candidate, or fill one reference list's motion vector
in AMVP mode.

[context.vive](context.vive) applies coding-tree, tile, Z-order and parallel
merge-region rules before reading a neighbour. [merge.vive](merge.vive)
builds the ordered spatial, temporal, combined and zero-motion candidates.
[predict.vive](predict.vive) searches the two spatial candidate groups for the
requested list and reference picture. Both use [temporal.vive](temporal.vive)
for bottom-right and centre colocated prediction and
[distance.vive](distance.vive) for signed distance scaling.

FFmpeg retains reference pictures, motion fields, parameter sets and the frame
progress primitive. The C adapter exposes these fields and supplies temporary
storage. Surface reads and writes the temporary candidate records and chooses
the reference row before each frame-thread wait. The decoder's interpolation
stage consumes the selected vector.

Build an independent stock control and a Surface-backed executable using
the pinned source archive. Run from the repository root.

```sh
W=/tmp/vive-hevc-mvs
python3 ports/ffmpeg/h26x/hevc_mvs/build.py stock --out "$W" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_mvs/build.py vive --out "$W" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_mvs/check.py "$W/stock" "$W/link/libvive_hevc_mvs.a"
make -C "$W/vive" fate-hevc SAMPLES="$FATE_SAMPLES"
```

The direct comparison links both implementations to the same FFmpeg libraries.
It checks all returned candidate fields, neighbour flags and the sequence of
reference-row waits across tile edges, coding-unit partitions, missing
colocated pictures, reference-list combinations and temporal distance changes.
The upstream FATE targets independently compare decoded output to FFmpeg's
published references.

The motion-vector implementation is adapted from FFmpeg, copyright
2012–2013 Guillaume Martres and 2013 Anand Meher Kotra, under LGPL-2.1-or-later.
[Pinned upstream implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/mvs.c)
