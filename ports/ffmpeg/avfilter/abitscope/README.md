# Audio bit scope

`abitscope` shows how often each bit is set in a channel's samples. Bars
draw a fresh picture for each audio block. Trace mode writes the next
scanline into a retained picture and wraps at the bottom. Both modes read
the original sample bits, including the representation of floating-point
zeros, infinities and NaNs.

[bits.vive](bits.vive) counts set bits by position and draws the selected
mode into the visible RGBA plane. It handles 8-, 16-, 32- and 64-bit samples
in either byte order. [frame.vive](frame.vive) selects channel colours,
computes the audio hop from the video rate and manages the frame lifetime
and scanline cursor. The native adapter provides the FFmpeg formats,
colour parser, AVFrame buffers and filter links. It releases the allocated
channel palette during teardown.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.abitscope.build stock --out /tmp/abitscope --archive ffmpeg.tar.gz
python3 -m avfilter.abitscope.build vive --out /tmp/abitscope --archive ffmpeg.tar.gz
python3 -m avfilter.abitscope.check /tmp/abitscope/stock/ffmpeg /tmp/abitscope/vive/ffmpeg --native
```
