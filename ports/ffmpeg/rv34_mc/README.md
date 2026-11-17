# RealVideo motion prediction

[motion.vive](motion.vive) predicts RV30 and RV40 macroblocks. It splits signed motion vectors into luma and chroma phases, waits for the reference row, extends blocks at picture edges, and schedules the installed interpolation kernels. A direct B macroblock can use four independent vector pairs. RV40 also supports temporal weighting into two temporary planes before the final blend.

The adapter projects FFmpeg's frame state and invokes its VideoDSP, interpolation, blend, and thread-progress callbacks. This preserves the reference-picture and threading interface for both registered decoders.

Use the pinned FFmpeg 8.1.1 archive in `ARCHIVE` and the FATE media directory in `SAMPLES`.

```sh
P=ports/ffmpeg/rv34_mc
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40
```

The direct probe compares destination pixels, padding, both references' temporary blocks, edge scratch, and reference-row waits with the original decoder. It covers rounded and prescaled weights, quarter- and third-pixel motion, extreme displacements, rectangular partitions, and reversed rows.
