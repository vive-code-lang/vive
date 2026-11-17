# RealVideo motion vectors

[syntax.vive](syntax.vive) decodes signed interleaved Exp-Golomb vector differences for each RV30/RV40 macroblock type. It preserves FFmpeg's cached or indexed bit reader state after valid and invalid codes.

[fields.vive](fields.vive) reconstructs forward and backward motion fields. It reads available neighbors, applies a median or B-picture predictor, and scales colocated vectors for direct macroblocks. As partitions become ready it invokes motion compensation and clears the forward list when direct prediction finishes.

The native adapter projects FFmpeg's bit reader, motion-vector grid, reference progress and motion callbacks. The direct comparison checks all reader registers, rejected packets, both full motion grids and the vectors visible at each compensation call.

```sh
P=ports/ffmpeg/rv34_vectors
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40
```
