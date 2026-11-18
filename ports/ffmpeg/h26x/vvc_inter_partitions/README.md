# VVC geometric and affine inter prediction

[prediction.vive](prediction.vive) walks the component planes for geometric partitioning and the subblocks for affine motion. It resolves the two geometric references in decode order, dispatches scaled or unscaled prediction, and blends the two predictors. Affine prediction selects scaled, uni- or bidirectional luma prediction and derives a chroma motion vector at the subsampled grid positions.

[geometry.vive](geometry.vive) derives directional offsets and signed sampling strides from the partition angle and distance. Its rounded distance formula generates all six 112×112 weight masks at build time. The target exports FFmpeg’s original immutable weight-array symbol. Native motion and blend callbacks receive the same pointer offsets and signed strides as the original decoder.

With `ARCHIVE` set to FFmpeg 8.1.1, `OUT` to a scratch directory and `SAMPLES` to the FATE sample tree, run these commands from the repository root.

```sh
P=ports/ffmpeg/h26x/vvc_inter_partitions
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE" --core core
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE" --core core
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-vvc
```
