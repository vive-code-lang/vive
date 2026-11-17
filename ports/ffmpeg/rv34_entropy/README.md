# RealVideo coefficient coding

[tables.vive](tables.vive) selects codebooks by quantizer and builds the decoder’s 117,592-cell VLC table from the pinned RV30/RV40 code lengths. It orders symbols by length and uses the same two-level table representation as RV40’s slice decoder.

[coefficients.vive](coefficients.vive) decodes luma and chroma coded-block patterns, walks each 4×4 block’s four quadrants, and applies the signed escape and inverse-quantization rules. The adapter passes the installed tables, writable coefficient block and original FFmpeg reader state.

```sh
P=ports/ffmpeg/rv34_entropy
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40
```

The direct probe compares all table cells and table descriptors, then runs every reader layout against stock on coded patterns, saved bit-reader registers, coefficient writes and preserved neighboring values.
