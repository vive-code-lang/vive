# VVC adaptive loop filter DSP

[The filters](pixels.vive) apply the luma and chroma diamond kernels and the cross-component correction. The vertical radius shrinks as a row approaches a virtual boundary. [The classifier](classify.vive) computes four directional gradients per sample pair, classifies each 4×4 block, and selects the orientation, filter coefficients and clipping thresholds. FFmpeg supplies padded sample planes, the signalled filter banks and per-thread scratch space.

Build the registered FFmpeg 8.1.1 decoder with `ARCHIVE` pointing to the pinned source tarball and `OUT` to a scratch directory.

```sh
P=ports/ffmpeg/h26x/vvc_alf
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$OUT/src-stock/libavcodec" -I"$P" \
   "$P/check.c" "$OUT/link/libvive_vvc_alf.a" "$OUT/stock/libavcodec/libavcodec.a" \
   "$OUT/stock/libavutil/libavutil.a" -lm -o "$OUT/check"
"$OUT/check"
```

The direct test compares the stock callback table with Surface across 8-, 10-, and 12-bit planes, virtual-boundary positions, positive and negative strides, block shapes, and all chroma subsampling modes. The upstream VVC FATE suite exercises the registered callbacks in the decoder. Other loop filters, buffer preparation and scheduling have separate owners.
