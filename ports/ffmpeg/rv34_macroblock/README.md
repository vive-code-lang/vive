# RealVideo macroblock reconstruction

[header.vive](header.vive) selects intra and inter macroblock types, reads the required prediction modes, builds neighbor availability and marks edges where motion changes. The edge mask includes both sides of a boundary when RV30 requests it. The decoder records coded-block and quantizer metadata before returning a malformed header error.

[reconstruct.vive](reconstruct.vive) maps prediction modes to the available surrounding pixels, decodes residuals in picture order, and combines grouped DC values with the luma and chroma transforms. The native adapter projects FFmpeg's picture state and invokes its installed entropy, prediction, motion and transform callbacks.

```sh
P=ports/ffmpeg/rv34_macroblock
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40
```

The direct test runs the original and checked macroblock logic with the same controlled entropy inputs and real pixel/transform callbacks. It compares decoded planes, untouched padding, neighbor flags, motion-edge masks, worker scratch, and the order and arguments of coefficient reads. Public decode tests exercise the actual bitstream instead.
