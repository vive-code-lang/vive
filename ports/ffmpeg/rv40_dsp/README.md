# RealVideo 4 pixel DSP

[pixels.vive](pixels.vive) supplies the RV40 decoder’s motion kernels. Luma uses six-tap filters for the 16 quarter-pixel positions of 8×8 and 16×16 blocks. The two one-dimensional half-pixel phases reuse H.264’s checked eight-bit filter. For diagonal motion RV40 clips each horizontal intermediate before applying the vertical filter. The final diagonal phase instead averages four neighboring samples.

The chroma kernels apply the RV40 per-phase rounding bias to bilinear interpolation. Two temporal weighting kernels preserve the decoder’s distinction between full precision and prescaled weights. [filter.vive](filter.vive) makes the deblocking strength decision from the four pixels along each edge, then applies the weak or dithered strong filter in place. A horizontal and a vertical edge use the same procedure with different strides. The FFmpeg adapter binds these workers to the original callback tables after architecture initialization.

Use the pinned FFmpeg 8.1.1 archive in `ARCHIVE` and the FATE media directory in `SAMPLES`.

```sh
P=ports/ffmpeg/rv40_dsp
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv40
```

The direct comparison covers every registered slot, including signed strides, all chroma positions, both weighting formulas, unchanged padding and prefilled destinations. Separate edge comparisons check strength selection, both output flags, the full neighboring region after each filter, and all dither offsets.
