# Speech normalization

FFmpeg's `speechnorm` changes the gain of individual positive and negative
half-waves. It accepts planar float and double audio. An incomplete period
can span input frames. The filter queues those frames until it has enough
period history to render them, then drains the remaining samples at EOF.

[periods.vive](periods.vive) measures a period's length, peak and sum of
squares at the input precision. It merges subthreshold sign changes and
carries same-sign periods across the duration cutoff. It selects the next
gain from the peak, RMS target, threshold and expansion/compression limits.

[render.vive](render.vive) either applies each channel's period gain
independently or finds a common gain and interpolates it across linked
channels. [frame.vive](frame.vive) selects channels, owns queued frames,
tracks output timestamps and handles live changes to linking. The native
adapter calls FFmpeg's frame, link, channel-layout, option and queue APIs.

The pinned analyzer's two ordered comparisons cannot advance past a NaN.
The checked analyzer counts a NaN as silence for detection and retains its
original sample for output. Finite samples use FFmpeg's period boundaries.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.speechnorm.build stock --out /tmp/speechnorm --archive ffmpeg.tar.gz
python3 -m avfilter.speechnorm.build vive --out /tmp/speechnorm --archive ffmpeg.tar.gz
python3 -m avfilter.speechnorm.check /tmp/speechnorm/stock/ffmpeg /tmp/speechnorm/vive/ffmpeg --native
```
