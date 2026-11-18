# Alpha removal

`blend.vive` composites every format that FFmpeg 8.1.1's `alphaless_fmt`
can send to `ff_sws_alphablendaway`. Surface chooses the chroma and alpha
rows, averages alpha over the chroma footprint, and applies FFmpeg's integer
rounding against a black or checkerboard background. The C adapter lends the
signed-stride plane rows from FFmpeg's context. Packed callers may share
input and destination storage. The checked reader observes earlier writes
through the live destination in that case.

Run the two public library APIs against a separately linked stock build with
the [combined build](../../upstream/media_build.py) output at `$build`.

```sh
python3 ports/ffmpeg/swscale/alpha/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The probe compares return values and complete destination allocations. Its
41 input/output pairs cover packed and planar RGB, luma and subsampled YUV,
the admitted sample depths from 8 to 16 bits, both input byte orders, both
backgrounds, and grid boundaries. `sws_scale` cases include signed plane
strides, odd pitches, sliced bottom-up input and overlapping storage.
`sws_scale_frame` runs with frame color metadata and referenced buffers.

For odd-height subsampled images, stock forward slice delivery provides the
reference for the repaired bottom-up path. This keeps the last short chroma
group inside its plane.
