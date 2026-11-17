# 18-band FIR equalizer

The registered `superequalizer` constructs a Kaiser-windowed impulse response from the user's eighteen gains and the input sample rate. Surface designs each of the 8,191 taps, transforms each input block, multiplies complex frequency bins and carries the overlap into the next output frame. The host supplies FFmpeg's registered real transform and frame allocation and scheduling primitives.

The fixed fifteen-term Bessel series publishes each exponent directly to the native compiler. This preserves FFmpeg's scalar precision, including its multiplication for the square term under directed rounding.

From the repository root:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.super_equalizer.build stock --out /tmp/super-equalizer --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.super_equalizer.build vive --out /tmp/super-equalizer --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.super_equalizer.check /tmp/super-equalizer/stock/ffmpeg /tmp/super-equalizer/vive/ffmpeg --native
```

The CLI exercises short, exact and multiple blocks, truncated tails, several sample rates, ten channels and nonfinite PCM. The linked filter graph compares retained input buffers and output under every native rounding mode, including PTS, metadata and the error during partial allocator setup.
