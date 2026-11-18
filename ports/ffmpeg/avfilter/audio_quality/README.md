# Audio signal-quality filters

`asdr`, `asisdr` and `apsnr` compare two planar audio streams at the
negotiated float or double precision. They forward the first stream and
report one measurement per channel when FFmpeg releases the filter.

[The sample procedures](metrics.vive) accumulate each channel's powers,
cross-products or squared errors and calculate the displayed decibel value.
The float path rounds its input products at float precision before adding
them to the double accumulator. The checked loops preserve the order of
each reduction. The peak measure keeps the native compiler's multiplication
and summation policy. Surface calculates the final measures using `log`,
`log10` and `fmax` through the target math library.

[The frame procedures](frames.vive) pair samples, partition work among
FFmpeg slice jobs, pass through disabled frames and release cached frames
on errors. Disabled frames still contribute to FFmpeg's sample count.
The adapter exposes the negotiated planes, FFmpeg's frame and thread APIs,
the channel-state storage and its log sink.

Run these commands from the repository root with the pinned FFmpeg 8.1.1
archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.audio_quality.build stock --out /tmp/audio-quality --archive ffmpeg.tar.gz
python3 -m avfilter.audio_quality.build vive --out /tmp/audio-quality --archive ffmpeg.tar.gz
python3 -m avfilter.audio_quality.check /tmp/audio-quality/stock/ffmpeg /tmp/audio-quality/vive/ffmpeg
```

The check compares the forwarded samples, FRAMECRC records and displayed
channel reports for independent and identical signals, silence, nonfinite
samples, timeline control and multichannel slice jobs. Public libavfilter
graphs also exercise unequal frame lengths, empty inputs, timestamp gaps and
all four floating-point rounding modes under a fixed input schedule. A
separate observer compares the stock slice's accumulated statistics and the
binary64 value passed to its logger before text formatting.
