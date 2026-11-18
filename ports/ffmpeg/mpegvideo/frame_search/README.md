# Picture-level motion search

The MPEG encoder uses the [Surface controller](frames.vive) to choose how to code each macroblock. The P-picture prepass seeds motion from neighbouring blocks. The forward pass compares intra, predicted, field and four-vector costs. For a B picture it considers the past and future references, their bidirectional refinement and MPEG-4's colocated direct vectors. The chosen mode and vectors feed the following blocks, and the variance feeds rate control.

The controller shares [spatial prediction](../partition_search/predictors.vive) with field and four-vector search. Its adapter exposes the encoder's tables, measurements, integer square root and subordinate searches. It passes the bounded predictor view into the full-pixel search. FFmpeg owns the pictures, scratch storage, metric dispatch and scheduling.

```sh
python3 ports/ffmpeg/mpegvideo/frame_search/check.py "$OUT/stock" "$OUT/vive"
```

The probe records predictor state, candidate types, motion vectors, scene scores and accumulated variance at each macroblock. It reuses the [motion search inputs](../motion_search/check.py) and compares the completed bitstreams. It reports the first different macroblock by encoding configuration. The cases include subpixel precision, field search, four-vector decisions, two B pictures, prepass history and different distortion metrics.

The source follows FFmpeg 8.1.1 `libavcodec/motion_est.c`, under LGPL-2.1-or-later.
