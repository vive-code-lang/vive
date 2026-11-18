# VVC prediction and palette CABAC

[prediction.vive](prediction.vive) reads the CABAC syntax for intra and inter
prediction, palette runs, merge candidates, motion-vector differences and
precision. It selects contexts from neighboring coding units, switches unary
prefixes to bypass bins, and reconstructs signed MMVD offsets. Dual-tree chroma
looks up its colocated luma prediction mode to select the merge-candidate limit.

The reader uses the shared [bin operations](../vvc_cabac/bins.vive) and
[H.266 context table](../vvc_cabac/contexts.vive). The adapter supplies
FFmpeg’s neighbor lookup and typed fields. It keeps the installed arithmetic
decoder and adaptive probability state in place.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cabac_prediction.build /tmp/vvc-prediction/link
python3 ports/ffmpeg/h26x/vvc_cabac_prediction/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC decoder, parser and demuxer, rawvideo encoder, scale filter and
framecrc muxer in both builds. Enable `--enable-libvive-vvc-cabac-prediction`
in the Surface build. The checker compares the results, CABAC range and cursor,
changed probability states, and motion vectors for all 53 reader entry points.
It then decodes the upstream VVC frame references.
