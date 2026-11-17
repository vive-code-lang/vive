# Multichannel audio delay

FFmpeg's `adelay` buffers each planar channel independently. The common delay
becomes silent output frames. Shorter per-channel rings hold the remaining
delay. At EOF the filter sends silence through those rings to drain the stream.

[options.vive](options.vive) interprets sample, second and millisecond delays,
applies the `all` option and handles live `delays` commands. It preserves
FFmpeg's prefix handling when a later channel's command argument is invalid.
[ring.vive](ring.vive) copies opaque sample bytes through the circular buffers
and rearranges their retained history on a live resize. U8P uses 0x80 for
silence. S16P, S32P, FLTP and DBLP use zero bytes. [frames.vive](frames.vive)
handles backpressure, frame ownership, timestamps, timeline bypass and EOF.

The native adapter accesses FFmpeg links, AVFrames and allocations, performs
time-base rescaling, and calls FFmpeg's existing token and numeric scanners.
The original public filter names and options select the checked implementation
when FFmpeg is configured with `--enable-libvive-delay`.

Run from the repository root with the pinned FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.delay.build stock --out /tmp/delay-build --archive ffmpeg.tar.gz
python3 -m avfilter.delay.build vive --out /tmp/delay-build --archive ffmpeg.tar.gz
python3 -m avfilter.delay.check /tmp/delay-build/stock/ffmpeg /tmp/delay-build/vive/ffmpeg --rounding
make -C /tmp/delay-build/vive fate-filter-adelay
```

The check compares PCM and FRAMECRC for all five sample formats, including ten
channels, long padding, partial final frames, runtime growth/shrink commands
and timeline changes. For constant delays it also computes each expected
sample position independently. The libavfilter caller also changes the
floating-point rounding direction and measures where the first input sample
appears after configuration and a live command.
