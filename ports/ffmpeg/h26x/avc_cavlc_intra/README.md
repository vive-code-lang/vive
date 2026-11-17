# H.264 CAVLC intra prediction

The registered CAVLC macroblock decoder runs [prediction.vive](prediction.vive)
after it fills the neighbour caches. The worker reads the transform-size flag,
predicted luma modes and Exp-Golomb chroma mode with FFmpeg's padded bit-reader
semantics. Both AVC entropy decoders use the same
[prediction cache](../intra_modes/prediction_cache.vive) and
[edge-mode rules](../intra_modes/modes.vive). The saved boundary retains the
signalled modes; the reconstruction cache receives any DC substitutions.

From the repository root, supply the pinned FFmpeg 8.1.1 archive and an
unmodified build of that revision.

```sh
python3 ports/ffmpeg/h26x/avc_cavlc_intra/build.py vive --out "$OUT" --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/avc_cabac/intra_prediction_check.py "$STOCK" --entropy cavlc
make -C "$OUT/vive" fate-h264 SAMPLES="$FATE_SAMPLES"
```

The direct comparison records the bit cursor, saved boundary, luma and chroma
modes at FFmpeg's trace and error callbacks, including on refused blocks.
