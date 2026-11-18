# Waveform monitor

The registered `waveform` filter uses Surface for format selection, output geometry, component placement, intensity, tint, all eight scope projections, instant and retained extrema, and graticule lines and labels. The adapter binds the negotiated frame planes, the peak storage, the font and graticule tables, and the slice workers.

The horizontal axis of a column scope preserves the input column. Intensity selects the vertical coordinate of each output mark. A row scope exchanges the two axes. Stacking allocates one intensity scale per enabled component. Parade mode gives each component its own range of columns or rows. Peak envelopes persist in the filter context between frames.

```sh
python3 ports/ffmpeg/avfilter/video_waveform/check.py "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg" \
  "$SAMPLES/h264/crew_cif.nal"
```

The comparison exercises three successive decoded frames, 8–12-bit pixels, multiple plane layouts, negative stride, runtime changes and rejected options. With a format-preserving filter such as `vflip` upstream, FFmpeg can initially advertise several input depths before resolving the actual source format. Selecting a grid too early can yield an 8-bit output buffer for a 10-bit source. Surface lets the graph merge the newly installed input list before choosing the grid. The negative-stride regression case compares the inferred depth against a stock graph with the same source depth explicitly selected.
