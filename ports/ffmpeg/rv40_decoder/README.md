# RealVideo 4 decoder callbacks

[syntax.vive](syntax.vive) reads slice dimensions and headers, predicts single or paired intra modes from adjacent blocks, and decodes macroblock skip runs and picture-specific type codes. [tables.vive](tables.vive) constructs the decoder's 115 active variable-length codebooks from their canonical symbols and lengths. The native host owns the table storage and initializes it once across decoder threads.

[filter.vive](filter.vive) computes the edge masks, thresholds and traversal order for each macroblock row. It sends each selected edge to the installed strength, weak-filter or strong-filter callback. The [RV40 DSP provider](../rv40_dsp/) implements those pixel operations in Surface. The decoder also uses FFmpeg's image-size check for the public size limits and diagnostics.

With the pinned FFmpeg 8.1.1 archive, a scratch output directory, and the FATE samples:

```sh
P=ports/ffmpeg/rv40_decoder
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv40
```

The direct comparison checks the entire VLC table against FFmpeg, reader state and partially decoded blocks for valid and truncated packets, and all three pixel planes and masks after each filtered row. It exercises both reader layouts with bounds checking on and off.
