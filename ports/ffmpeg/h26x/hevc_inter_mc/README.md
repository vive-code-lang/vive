# HEVC inter prediction geometry

[inter.vive](inter.vive) prepares the reference windows for luma quarter-pixel and chroma eighth-pixel interpolation. It splits signed motion vectors into pixel positions and phases, applies chroma subsampling, selects the width slot and chooses the weighted or unweighted DSP callback. For bidirectional prediction it prepares both references before producing the signed intermediate samples. A unidirectional reference into the current picture is copied before the output write.

[edge.vive](edge.vive) copies each clipped reference rectangle and repeats the nearest coded sample beyond a picture edge. It supports one- and two-byte pixels and either direction of row stride. The adapter binds FFmpeg frame planes, per-reference weights, the decoder's two border buffers and its installed HEVC interpolation callbacks.

Set `ARCHIVE` to the pinned FFmpeg 8.1.1 archive and `OUT` to a scratch directory. Run from the repository root.

```sh
P=ports/ffmpeg/h26x/hevc_inter_mc
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
```

The differential calls the four private wrappers from the stock source and compares the entire destination, signed intermediate block and both padded border buffers. It includes 8-, 9-, 10- and 12-bit pictures, current-picture overlap, distant motion vectors, signed strides, all HEVC block widths, and weighted single and double references. The upstream `fate-hevc-conformance-*` targets exercise the configured public decoder on real streams.
