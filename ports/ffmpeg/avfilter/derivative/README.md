# Audio derivative and integral

FFmpeg's `aderivative` subtracts the previous input sample on each channel.
`aintegral` adds the previous output sample. [row.vive](row.vive) implements
the negotiated planar S16, S32, FLT and DBL derivatives and FLT and DBL
integrals. Integer differences wrap to the output width. Each floating
operation rounds at the negotiated precision. An empty plane preserves history.

[frame.vive](frame.vive) owns each input and output frame, keeps the channels'
one-sample histories across frames and clears them on timeline bypass.
The native adapter exposes FFmpeg's frame allocator, property copy, format
and plane access, silence primitive, finalizer and downstream delivery.

To build the registered executables, run from the repository root with
`ffmpeg.tar.gz` pointing to the pinned FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.derivative.build stock --out /tmp/derivative --archive ffmpeg.tar.gz
python3 -m avfilter.derivative.build vive --out /tmp/derivative --archive ffmpeg.tar.gz
python3 -m avfilter.derivative.check /tmp/derivative/stock/ffmpeg /tmp/derivative/vive/ffmpeg
cc ports/ffmpeg/avfilter/derivative/check_frame.c /tmp/derivative/link/libvive_derivative.a -o /tmp/derivative/check_frame
/tmp/derivative/check_frame
```

The differential checks compare PCM bytes and FRAMECRC timestamps, duration
and checksums across frame sizes, timeline transitions, one to ten channels,
integer extrema, floating infinities and NaN payloads. They also exercise
refused integer integral formats with FFmpeg's automatic conversion disabled.
The frame test injects failed allocations and a refused channel to check which
shells the filter delivers or releases.
