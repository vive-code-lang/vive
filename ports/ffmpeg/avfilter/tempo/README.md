# Audio tempo

FFmpeg's `atempo` filter changes playback speed with waveform-similarity overlap-add. It supports packed U8, S16, S32, float and double audio. The checked implementation keeps three windows of interleaved input so it can move a fragment backwards or forwards after measuring its correlation with the previous fragment.

- [stream.vive](stream.vive) loads fragments, aligns them, blends their overlap and drains the remaining samples at EOF.
- [dsp.vive](dsp.vive) creates the Hann window, selects a mono alignment signal, multiplies complex spectra, finds the correlation peak and blends samples in their original format. FFmpeg's AVTX library executes the forward and inverse transforms.
- [state.vive](state.vive) stores sample positions, the two fragment descriptors and the origin used when the tempo changes. [filter.vive](filter.vive) owns the input frame, chooses output sizes and timestamps, and handles configuration, allocation and release.

Build and compare both registered binaries from the repository root using the pinned FFmpeg archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.tempo.build stock --out /tmp/atempo --archive ffmpeg.tar.gz
python3 -m avfilter.tempo.build vive --out /tmp/atempo --archive ffmpeg.tar.gz
python3 -m avfilter.tempo.check /tmp/atempo/stock/ffmpeg /tmp/atempo/vive/ffmpeg --native
```

The CLI comparison checks PCM and frame timestamps across formats, window sizes, tempos and live commands. The public API fixture changes frame sizes and tempo during a stream, retains references to input buffers, and checks timing, metadata and repeated EOF under each floating-point rounding mode. Upstream's `fate-filter-atempo` target uses the retained `filter-reference/atempo.pcm` sample.
