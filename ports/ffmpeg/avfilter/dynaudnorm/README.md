# Dynamic Audio Normalizer

FFmpeg's `dynaudnorm` adjusts gain over a sliding window. It can remove a
channel's DC offset, compress peaks, follow a target RMS, and link channels.
The analysis hop and Gaussian smoothing window can change during playback.

- [samples.vive](samples.vive) measures each plane, applies DC correction and compression, and interpolates per-sample gains.
- [history.vive](history.vive) builds the Gaussian kernel and maintains the original, minimum, smoothed and threshold histories. Its reduction exposes contiguous arrays to the native compiler.
- [analysis.vive](analysis.vive) selects channels and builds per-channel or shared gain decisions. It maintains the overlapping window and sets the variables for a user-supplied gain expression.
- [frame.vive](frame.vive) owns frames, delayed timeline flags, output PTS and EOF padding. [config.vive](config.vive) computes hop and frame sizes and resizes histories on live commands.
- [adapter.h](adapter.h) and [samples_adapter.h](samples_adapter.h) connect these workers to FFmpeg's frame buffers, expressions, worker threads and filter links.

On a live frame-length change, the checked configuration grows the analysis
buffer if the old allocation cannot hold the new window. Existing samples
stay available for the next overlapping hop.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.dynaudnorm.build stock --out /tmp/dynaudnorm --archive ffmpeg.tar.gz
python3 -m avfilter.dynaudnorm.build vive --out /tmp/dynaudnorm --archive ffmpeg.tar.gz
python3 -m avfilter.dynaudnorm.check /tmp/dynaudnorm/stock/ffmpeg /tmp/dynaudnorm/vive/ffmpeg --native
```
