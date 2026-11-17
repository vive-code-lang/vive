# H.264 slice deblocking

The slice filter visits decoded macroblocks in the original row and MBAFF-pair order. [schedule.vive](schedule.vive) computes plane addresses and field strides, saves the prediction borders, prepares each macroblock for filtering, and restores the slice row and chroma QPs when it finishes. It uses the shared byte-copy procedure for border snapshots. It preserves the original 4:4:4 behavior when luma and chroma have different strides.

The [cache preparation](../avc_filter_cache/cache.vive) locates the left and upper neighbors, respects slice boundaries, and decides whether QP is low enough to skip an edge. It adapts CAVLC 8×8 residuals for deblocking. The [motion and reference cache](../avc_filter_cache/motion.vive) assembles both lists from their original block coordinates. [Macroblock scheduling](../avc_deblock/README.md) consumes those caches.

The combined build enables `avc-filter-slice` and `avc-filter-cache`. The two native library builders also accept a stock FFmpeg 8.1.1 build with H.264 enabled for the independent comparisons. Set `FFMPEG_STOCK_BUILD` to that build, then run from the repository root

```sh
export PYTHONPATH=ports/ffmpeg
H26X="$PWD/ports/ffmpeg/h26x"
O=/tmp/vive-avc-filter
python3 -m h26x.avc_filter_slice.build "$O/slice" --core "$PWD/core" --no-local-exports
python3 -m h26x.avc_filter_cache.build "$O/cache" --core "$PWD/core" --no-local-exports
make -C "$FFMPEG_STOCK_BUILD" -f Makefile -f "$H26X/service_check.mk" \
  CHECK_SOURCE="$H26X/avc_filter_slice/check_border.c" CHECK_LIB="$O/slice/libvive_avc_filter_slice.a" \
  CHECK_OUT="$O/check-border" "$O/check-border"
"$O/check-border"
make -C "$FFMPEG_STOCK_BUILD" -f Makefile -f "$H26X/service_check.mk" \
  CHECK_SOURCE="$H26X/avc_filter_cache/check_cache.c" CHECK_LIB="$O/cache/libvive_avc_filter_cache.a" \
  CHECK_OUT="$O/check-cache" "$O/check-cache"
"$O/check-cache"
```

The border differential checks both complete banks, including untouched macroblocks, with alternate chroma strides, field pairs, forward and reverse rows, and eight- and high-bit-depth layouts. The cache differential compares the entire slice context after each call, including suppressed and untouched cache entries.
