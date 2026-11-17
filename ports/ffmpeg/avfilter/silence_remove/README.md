# Silence removal

FFmpeg's registered `silenceremove` filter accepts packed binary32 and
binary64 audio. [detectors.vive](detectors.vive) maintains the six supported
window statistics. [trim.vive](trim.vive) combines channel decisions,
counts start/stop periods, restarts trimming and flushes the requested
amount of retained silence. [filter.vive](filter.vive) initializes the
public options, owns the input/output frames, schedules requests and status
changes, and chooses copied or rewritten timestamps. The adapter binds
FFmpeg's options, frame buffers, links and allocator.

From the repository root, compare the two registered FFmpeg 8.1.1 builds.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.silence_remove.build stock --out /tmp/sr --archive ffmpeg.tar.gz
python3 -m avfilter.silence_remove.build vive --out /tmp/sr --archive ffmpeg.tar.gz
python3 -m avfilter.silence_remove.check /tmp/sr/stock/ffmpeg /tmp/sr/vive/ffmpeg --native
make -C /tmp/sr/stock fate-filter-silenceremove
make -C /tmp/sr/vive fate-filter-silenceremove
```

The CLI compares retained PCM, frame boundaries, PTS, timeline bypass and
runtime threshold updates. The native fixture reads the initialized
stop-period option and exercises link reconfiguration, buffer identity and
rounding changes between callbacks.
