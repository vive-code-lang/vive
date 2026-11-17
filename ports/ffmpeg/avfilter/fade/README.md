# Audio fades

The registered `afade` and `acrossfade` filters accept packed and planar S16,
S32, FLT and DBL. [frame.vive](frame.vive) converts option times to samples,
selects the fade window and manages writable or shared frames.
[cross.vive](cross.vive) buffers multiple inputs, reserves both fades for a
short intermediate clip and advances output timestamps as it forwards frames.
[row.vive](row.vive) applies [the gain curves](gain.vive) or mixes two inputs
in binary64 before converting to the negotiated sample format.

FFmpeg supplies AVOption parsing, graph scheduling, frames and audio buffers.
The adapter borrows their planes for one call. Surface evaluates curves,
interpolates their endpoints and mixes samples using the caller’s native
floating-point environment. It truncates integer PCM with the standard
library’s native conversion. When a mixed value exceeds the signed range,
upstream’s C conversion leaves the PCM result unspecified.

Build and compare both binaries from the repository root with a copy of the
pinned FFmpeg 8.1.1 archive:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.fade.build stock --out /tmp/vive-fade --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.fade.build vive --out /tmp/vive-fade --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.fade.check /tmp/vive-fade/stock/ffmpeg /tmp/vive-fade/vive/ffmpeg --api
```

The comparison exercises all 24 curves, frame sharing, live commands,
overlapping and consecutive fades, and empty inputs. It compares raw sample
bytes, per-frame checksums and timestamps, and refusal of invalid options.
