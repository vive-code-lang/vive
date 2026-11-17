# Oversampled audio soft clipping

FFmpeg’s `asoftclip` applies one of nine clipping curves to float or double
audio. It can oversample by an integer factor from 1 to 64. Each channel
retains a separate pair of low-pass delay lines for each factor, so returning
to a previous factor restores that factor’s filter history.

[config.vive](config.vive) constructs the anti-alias filter coefficients at
the input rate. [plane.vive](plane.vive) inserts zeros between samples, runs
the first low-pass filter, clips the oversampled signal, and filters and
decimates the result. [curves.vive](curves.vive) defines the hard, tanh,
atan, cubic, exponential, algebraic, quintic, sine and erf transfer curves.
It preserves each source precision, including the double intermediate in
FFmpeg's single-precision arctangent and exponential.

[frame.vive](frame.vive) selects writable input reuse, computes the expanded
output size and divides independent channels among FFmpeg's worker threads.
The native adapter loans the actual PCM planes, owns the persistent allocation
and calls FFmpeg's allocation, property, threading and delivery APIs.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.softclip.build stock --out /tmp/softclip --archive ffmpeg.tar.gz
python3 -m avfilter.softclip.build vive --out /tmp/softclip --archive ffmpeg.tar.gz
python3 -m avfilter.softclip.check /tmp/softclip/stock/ffmpeg /tmp/softclip/vive/ffmpeg --native
```
