# HEVC intra prediction

The FFmpeg HEVC decoder calls [intra.vive](intra.vive) for all four block sizes at 8, 9, 10 and 12 bits. [neighbors.vive](neighbors.vive) determines whether the neighboring transform blocks precede this one in Z scan, gathers the boundary pixels, and substitutes missing references. Constrained intra prediction also consults the decoded picture's motion-field grid. [filter.vive](filter.vive) selects the three-tap or strong bilinear filter when the signaled mode permits it. [pixels.vive](pixels.vive) writes the planar, DC or angular result.

[layout.vive](layout.vive) selects the depth table and computes the byte windows for the frame, reference samples and prediction block. The adapter supplies the FFmpeg pointers and field layouts. The decoder and standalone pixel callbacks share the predictor, including the order of DC and axial boundary filtering for overlapping output rows. The registered build leaves the stock predictor out of the HEVC prediction translation unit.

Build the checked FFmpeg with the pinned archive, then compare its workers against an independent stock build. Run from the repository root with `ARCHIVE` set to the pinned FFmpeg tarball and `OUT` set to a scratch directory.

```sh
P=ports/ffmpeg/h26x/hevc_intra
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$OUT/src-stock/libavcodec" -I"$P" \
  "$P/check.c" "$OUT/link/libvive_hevc_intra.a" "$OUT/stock/libavcodec/libavcodec.a" \
  "$OUT/stock/libavutil/libavutil.a" -lm -o "$OUT/check"
"$OUT/check"
```

The comparison exercises all 35 modes, signed strides, 4:2:0, 4:2:2 and 4:4:4 geometry, candidate masks, constrained prediction, picture boundaries and retained padding. To exercise the registered public decoder, run the six dedicated upstream conformance tests in each build directory.

```sh
make SAMPLES="$SAMPLES" fate-hevc-conformance-CIP_A_Panasonic_3 \
  fate-hevc-conformance-cip_B_NEC_3 fate-hevc-conformance-CIP_C_Panasonic_2 \
  fate-hevc-conformance-IPRED_A_docomo_2 fate-hevc-conformance-IPRED_B_Nokia_3 \
  fate-hevc-conformance-IPRED_C_Mitsubishi_3
```
