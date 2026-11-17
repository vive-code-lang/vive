# HEVC prediction-unit modes

[units.vive](units.vive) decodes each coding block's luma prediction flags before consuming the corresponding MPM indices or remaining-mode ranks. It writes each partition's result immediately so later partitions see it as a neighbor. [modes.vive](modes.vive) builds the three-mode candidate list, maps luma to the signaled chroma mode and fills the picture's mode and motion-field grids. It also initializes the defaults for PCM, skip and inter paths.

The registered FFmpeg feature is `--enable-libvive-hevc-intra-units`. From the repository root, set `ARCHIVE` to the pinned FFmpeg 8.1.1 archive and `OUT` to a scratch directory.

```sh
P=ports/ffmpeg/h26x/hevc_intra_units
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
```

The comparison compiles the private helpers from the unmodified stock source and runs consecutive coding units through both implementations. It compares the CABAC register/cursor state, all three component-mode arrays, the retained MPM and remaining-mode indices and both per-picture grids.
