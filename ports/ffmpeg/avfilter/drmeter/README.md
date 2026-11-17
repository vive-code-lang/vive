# Dynamic-range meter

The registered `drmeter` audio filter passes through packed and planar float
frames. [meter.vive](meter.vive) accumulates squared samples and peaks in the
configured time window, records the completed windows in per-channel
histograms, and reports the channel and overall dynamic range at teardown.
The FFmpeg adapter supplies frame views, zeroed state, downstream delivery
and the log sink.

The report follows FFmpeg 8.1.1's treatment of the final partial window. It
rounds the loudest-fifth population before adding the tail, includes the
whole bin that crosses that population, and uses the second-highest peak
with repetitions. An exact window boundary produces the upstream “No data”
message. Rounding and intermediate operations observe the caller's floating
environment.

Build and compare the public filter with a stock FFmpeg from the same pinned
archive. Run these commands at the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.drmeter.build stock --out /tmp/drmeter --archive ffmpeg.tar.gz
python3 -m avfilter.drmeter.build vive --out /tmp/drmeter --archive ffmpeg.tar.gz
python3 -m avfilter.drmeter.check /tmp/drmeter/stock/ffmpeg /tmp/drmeter/vive/ffmpeg --native
```

The CLI comparisons cover empty input, complete and partial windows, tied
bins, extended channel planes, subnormals and nonfinite samples. The native
fixture observes buffer identity and PTS while changing the rounding mode
between configuration, frame delivery and teardown.
