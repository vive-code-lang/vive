# RealVideo 3 decoder callbacks

[syntax.vive](syntax.vive) reads slice headers, picture resizing data, macroblock types, and the pairs of 4×4 intra prediction modes. It preserves the original bit-reader position and completed writes if a packet ends early or carries an invalid mode. [filter.vive](filter.vive) prepares deblocking masks and filters vertical edges before horizontal edges. Luma has a 4×4 grid per macroblock and each chroma plane has a 2×2 grid.

The registered RV30 decoder passes packet views, macroblock tables and picture planes to these workers. FFmpeg owns the decoder context, the packet, and the decoded frames. The common RV30/RV40 frame decoder, motion compensation, and inverse transforms have separate providers.

```sh
P=ports/ffmpeg/rv30_decoder
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30
```

The direct check compares return values, slice fields and complete cached or indexed reader state in both bounds-checking modes, intra-mode history including partial writes, and all three planes after each filtered row.
