# HEVC transform tree

The registered HEVC decoder calls [tree.vive](tree.vive) to visit transform blocks in bitstream order. The tree chooses when to read CABAC split and coded-block flags, carries both 4:2:2 chroma flags through each subdivision, selects intra modes, calls the transform-unit decoder, and updates the deblocking maps after a successful leaf. Each level stores its quadrant and four inherited flags in six bits. [grid.vive](grid.vive) writes the luma coded-block grid. Bypass updates dispatch through FFmpeg’s shared minimum-PU map routine, supplied by the [block syntax provider](../hevc_block_syntax/pcm.vive) when enabled.

The FFmpeg adapter supplies the decoder's entropy, transform-unit and boundary-strength callbacks. The tree calls the existing transform-unit entry so the [Surface unit](../hevc_unit/unit.vive) can be enabled independently.

Set `ARCHIVE` to the pinned FFmpeg 8.1.1 tarball and `OUT` to a scratch directory. Run from the repository root.

```sh
P=ports/ffmpeg/h26x/hevc_tree
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
```

The differential runs the pinned C traversal and the Surface traversal with identical entropy inputs. It compares callback order and arguments, per-leaf intra modes and flags, cell writes, and the point at which a refused unit stops the traversal. To check decoded pictures, run the configured upstream `fate-hevc-conformance-*` targets from the checked build with `SAMPLES` pointing at the FFmpeg FATE corpus.
