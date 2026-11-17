# Waveform displays

FFmpeg's `showwaves` renders streaming audio using a rolling sample history.
`showwavespic` retains its input until EOF and emits one image. It averages
or selects the peak of the absolute samples in each column, assigning the
remainder to the last column. Both filters accept packed 16-bit audio and
can produce RGBA or grayscale video.

[config.vive](config.vive) derives the declared frame rate and history size,
parses the colour list and scales channel colours. [frame.vive](frame.vive)
uses the fractional sample clock, manages frame and queue ownership, and
handles EOF. [draw.vive](draw.vive) maps the input and retained samples to
columns. [raster.vive](raster.vive) turns signed amplitudes into points,
lines, connected points or centered lines. Both filters share its four
amplitude scales and its colour compositor.

The native adapter obtains FFmpeg frames, timestamps and format lists and
calls the standard colour parser. On very tall images, a signed 16-bit
endpoint can land outside the visible channel band. Surface clips the
raster span to that band.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.showwaves.build stock --out /tmp/showwaves --archive ffmpeg.tar.gz
python3 -m avfilter.showwaves.build vive --out /tmp/showwaves --archive ffmpeg.tar.gz
python3 -m avfilter.showwaves.check /tmp/showwaves/stock/ffmpeg /tmp/showwaves/vive/ffmpeg --native
```
