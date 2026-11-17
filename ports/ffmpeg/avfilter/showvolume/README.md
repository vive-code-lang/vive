# Audio volume display

FFmpeg's `showvolume` turns planar float audio into an RGBA video meter. It
can measure each channel's peak or RMS level, display bars horizontally or
vertically, and retain a maximum-level marker across frames.

[frame.vive](frame.vive) negotiates formats, chooses the samples per video
frame, configures the display and owns input/output frame transfers.
[levels.vive](levels.vive) measures samples, converts linear and logarithmic
levels into pixel positions, and builds the per-channel colour gradient
from the user's FFmpeg expression. [raster.vive](raster.vive) fades the
cached picture, draws stepped bars and peak markers, and overlays channel
names and measured values onto a private writable output. Long labels are
clipped to the visible image.

The native adapter calls FFmpeg's frame, link, expression, font and
channel-name APIs, and formats the displayed decibel value. Each channel
stores its last level, held peak and peak age. The fade table has one entry
per possible RGBA component value.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.showvolume.build stock --out /tmp/showvolume --archive ffmpeg.tar.gz
python3 -m avfilter.showvolume.build vive --out /tmp/showvolume --archive ffmpeg.tar.gz
python3 -m avfilter.showvolume.check /tmp/showvolume/stock/ffmpeg /tmp/showvolume/vive/ffmpeg --native
```
