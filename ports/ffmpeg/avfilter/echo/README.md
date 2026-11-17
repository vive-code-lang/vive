# Audio echo filter

FFmpeg's registered `aecho` runs its option parser, tap setup, delay lines,
frame ownership and EOF drain in Surface. Each channel has a circular buffer of
original input samples. Every tap reads the channel's history at its own delay.
For S16P, S32P and FLTP, FFmpeg rounds the delayed sample times its decay to
binary32 before adding it to the binary64 mix. DBLP uses a binary64 product.
Both the source buffer and the ring can span multiple frames.

[options.vive](options.vive) tokenizes the delay and decay lists and checks both
their lengths and ranges. The native scanner implements FFmpeg's `%f` syntax.
[echo.vive](echo.vive) converts milliseconds to samples, computes saturation
warnings and applies the taps in order. [stream.vive](stream.vive) adopts a
writable input or allocates an output, preserves metadata, advances timestamps
and emits the remaining delayed samples on EOF. The adapter binds FFmpeg
registration, allocation, scheduling, diagnostics and per-plane byte views.

From the repository root, point `archive` to the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.echo.build stock --archive "$archive" --out /tmp/vive-echo
python3 -m avfilter.echo.build vive --archive "$archive" --out /tmp/vive-echo
python3 -m avfilter.echo.check /tmp/vive-echo
make -C /tmp/vive-echo/vive fate-filter-aecho
```

The CLI checks compare decoded PCM and frame checksums, timestamps and
durations. Cases cover clipping, nonfinite input, multiple and sub-sample
delays, unparseable option fields, independent channel histories and a drain
longer than one FFmpeg output frame. A libavfilter caller additionally checks
empty input and keeps a live reference to alternating input frames to force
both writable and copy-on-write paths. It compares the resulting PCM, rounding
mode and floating-point exception flags under every standard rounding mode.
The FATE target compares the registered filter with FFmpeg’s published audio
checksum for a generated stereo signal.
