# RealVideo 3 motion interpolation

[thirdpel.vive](thirdpel.vive) implements the nine luma phase pairs for 8×8 and 16×16 partitions. Integer motion reads the reference pixel. Fractional positions use a four-tap filter along each active axis. The two-thirds diagonal uses RealVideo's three-tap positive filter. Two-dimensional interpolation keeps the signed horizontal pass until the vertical pass rounds and clips the result. A bidirectional average blends this prediction with the previous destination pixel.

FFmpeg installs these workers in all 36 luma table slots that RV30 uses. Chroma uses FFmpeg's shared H.264 callback interface. The standalone Surface decoder enables the [existing checked chroma provider](../h264_mc_chroma/README.md) for both widths and both blend modes.

Build with the pinned FFmpeg archive and a scratch output directory.

```sh
P=ports/ffmpeg/rv30_dsp
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30
```

The direct comparison uses the installed tables, signed strides, and untouched padding. The FATE sample exercises the same prediction path in the registered RV30 decoder.
