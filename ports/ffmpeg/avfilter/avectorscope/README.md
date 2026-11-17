# Stereo vectorscope

`avectorscope` plots a stereo signal in RGBA with Lissajous or polar
coordinates, four amplitude scales, automatic zoom and live controls.

[project.vive](project.vive) decodes signed 16-bit or binary32 samples,
chooses the frame's zoom and projects both coordinates. Its native paired
unsigned-word conversion preserves each architecture's result when a sample
projects outside the coordinate range. Logarithmic scaling applies the
signal's sign before division, which affects pixel selection under directed
rounding.

[lines.vive](lines.vive) draws dots, Bresenham lines and anti-aliased lines,
and fades disjoint row slices. [frame.vive](frame.vive) negotiates stereo
audio, computes the audio hop, schedules the slices and owns the audio and
cached video frames. [adapter.h](adapter.h) connects those workers to FFmpeg's
frame, option, threading and filter-link APIs.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.avectorscope.build stock --out /tmp/avectorscope --archive ffmpeg.tar.gz
python3 -m avfilter.avectorscope.build vive --out /tmp/avectorscope --archive ffmpeg.tar.gz
python3 -m avfilter.avectorscope.check /tmp/avectorscope/stock/ffmpeg /tmp/avectorscope/vive/ffmpeg --native
```
