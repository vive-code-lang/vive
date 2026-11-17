# Audio compensation delay

`compensationdelay` mixes each channel with a delayed copy. FFmpeg negotiates
planar binary64 audio. Distance, air temperature, and sample rate select the
delay in samples.
[delay.vive](delay.vive) calculates propagation time, sizes the power-of-two
ring at the upper temperature setting, and applies the dry and wet gains.
Every channel has its own sample history and shares the frame's starting
position. The filter advances that history while its timeline is disabled.

[frame.vive](frame.vive) handles both frame owners. The native adapter reads
FFmpeg's options and channel pointers, allocates or releases AVFrames, copies
properties, and hands the selected frame downstream. FFmpeg's runtime option
parser feeds the same checked delay calculation as initial configuration.

Build stock and checked executables from the pinned FFmpeg 8.1.1 archive:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.compensationdelay.build stock --out /tmp/compensation --archive ffmpeg.tar.gz
python3 -m avfilter.compensationdelay.build vive --out /tmp/compensation --archive ffmpeg.tar.gz
python3 -m avfilter.compensationdelay.check /tmp/compensation/stock/ffmpeg /tmp/compensation/vive/ffmpeg
```

The comparison checks complete binary64 PCM and frame timing records. It
exercises circular-buffer wrap, temperature and distance limits, independent
channel history, nonfinite samples, frame metadata, timeline bypass, and
runtime changes to temperature, distance, and both gains.
