# Stereo phase meter

`aphasemeter` passes the stereo audio through with its average phase in each frame's metadata. Its optional detectors report intervals near mono or out of phase. Its optional RGBA output plots a row of sample phases and scrolls previous rows down the picture.

[phase.vive](phase.vive) computes each binary32 phase, accumulates the mean, classifies both thresholds and draws the graph. [frame.vive](frame.vive) schedules both outputs, tracks each interval and selects the metadata and log events. The native adapter supplies FFmpeg's frame buffers, formats, clock formatting, metadata dictionary and filter links.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.aphasemeter.build stock --out /tmp/aphasemeter --archive ffmpeg.tar.gz
python3 -m avfilter.aphasemeter.build vive --out /tmp/aphasemeter --archive ffmpeg.tar.gz
python3 -m avfilter.aphasemeter.check /tmp/aphasemeter/stock/ffmpeg /tmp/aphasemeter/vive/ffmpeg --native
```
