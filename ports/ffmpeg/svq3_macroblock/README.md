# Sorenson Video 3 macroblock decoding

[block.vive](block.vive) decodes the 34 SVQ3 macroblock types. It chooses forward, backward or bidirectional motion, checks intra prediction modes, updates the quantizer, and decodes luma and chroma residuals in the order specified by the stream. A rejected code leaves the bit reader and the partially decoded block at the same point as FFmpeg.

[cache.vive](cache.vive) restores predictors from neighboring macroblocks, decodes paired intra modes, and updates the motion, reference and coefficient-presence caches. The native adapter supplies FFmpeg's picture arrays, shared H.264 mode checks and the installed SVQ3 motion and coefficient callbacks.

```sh
P=ports/ffmpeg/svq3_macroblock
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
python3 "$P/packet_check.py" "$OUT/stock" "$OUT/vive" "$SAMPLES"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-svq3-1 fate-svq3-watermark
```

The direct comparison uses controlled motion and coefficient callbacks and the original mode checker. It compares each callback's arguments and order, both motion fields, the bit reader's full state, caches, diagnostics, and partially written coefficients. The packet comparison replaces the first video packet in a real QuickTime file. It exercises complete DC-128 and intra4/intra16 frames, all four residual overflow paths, a bad coded pattern, and an out-of-range quantizer. FATE supplies the original movie and watermark decoder references.
