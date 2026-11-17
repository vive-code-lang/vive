# VVC inverse transforms

[The Surface module](inverse.vive) implements all fourteen primary inverse transforms, low-frequency non-separable transforms (LFNST), joint residual prediction, block DPCM, adaptive colour and clipped pixel addition. The DCT-II uses the [integer cosine basis shared with HEVC](../cosine.vive), including the 64-point transform’s 32 active frequencies. The alternate transforms and LFNST use FFmpeg’s normative signed matrix tables. FFmpeg binds these workers after native CPU dispatch.

The complete registered check includes the pinned VVC FATE streams in addition to a direct FFmpeg DSP comparison. To run the latter with scratch build directory `OUT` and the pinned FFmpeg 8.1.1 archive at `ARCHIVE`, run the following commands.

```sh
P=ports/ffmpeg/h26x/vvc_itx
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
cc -O2 -I"$OUT/stock" -I"$OUT/src-stock" -I"$OUT/src-stock/libavcodec" -I"$P" \
    "$P/check.c" "$OUT/link/libvive_vvc_itx.a" "$OUT/stock/libavcodec/libavcodec.a" \
    "$OUT/stock/libavutil/libavutil.a" -lm -o "$OUT/check"
"$OUT/check"
```

The check compares the output coefficients and untouched stride gaps for every transform length, frequency-prefix size, all 95 LFNST modes and their fallback, joint residual aliasing, clipping and colour reconstruction at 8, 10 and 12 bits. See [NOTICE](NOTICE) for the retained terms on the upstream transform material.
