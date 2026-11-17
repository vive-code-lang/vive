# Lookahead audio limiter

FFmpeg's `alimiter` delays the input while it measures peaks across channels.
[engine.vive](engine.vive) schedules attack and release slopes against that
delay, updates the adaptive release from the active peaks, and writes the
output gain to interleaved binary64 samples. Input and output levels and the
release options can change while the filter is running.

[setup.vive](setup.vive) converts the options, sizes the sample ring and
initializes the delay. [frame.vive](frame.vive) trims the initial lookahead
when latency compensation is enabled, pairs output with queued input
timestamps, handles gaps in the stream, and drains the final delayed samples
at EOF. The adapter borrows AVFrame storage, allocates the ring and peak queue
together, and uses FFmpeg's frame, FIFO and filter-link APIs.

Build the two registered FFmpeg binaries from the pinned archive and run the
comparison from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.limiter.build stock --out /tmp/limiter --archive ffmpeg.tar.gz
python3 -m avfilter.limiter.build vive --out /tmp/limiter --archive ffmpeg.tar.gz
python3 -m avfilter.limiter.check /tmp/limiter/stock/ffmpeg /tmp/limiter/vive/ffmpeg
```

The check compares raw samples and frame timestamps, switches options during
a stream, exercises rejection of unsupported input, and retains an AVFrame
reference to check separate output under all four IEEE rounding modes.
A quiet input independently checks lookahead and EOF draining.
