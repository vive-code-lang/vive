# Audio decorrelation

Surface configures FFmpeg's seeded cascade of all-pass filters and runs its two delay lines per stage and channel. It uses the shared libavutil lagged-Fibonacci generator. Each channel processes one complete stage before the next, so each stage keeps its ring position across frames. FFmpeg supplies frame planes, the native allocator, the entropy source for an unspecified seed and the slice executor.

From the repository root:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.decorrelate.build stock --out /tmp/decorrelate --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.decorrelate.build vive --out /tmp/decorrelate --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.decorrelate.check /tmp/decorrelate/stock/ffmpeg /tmp/decorrelate/vive/ffmpeg --native
```

The comparison includes single-element rings, multistage delayed feedback, ten channels, threaded slices, disabled intervals, nonfinite inputs and rejected formats. The public API check replays an automatically chosen seed, exercises held frames under all four rounding modes and frees a partially allocated cascade.
