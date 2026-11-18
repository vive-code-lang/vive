# Denormal noise generator

FFmpeg's `adenorm` adds a small signal to floating-point audio. It can add a
constant, alternate every sample, alternate every 256 samples, or emit one
pulse every 256 samples. [noise.vive](noise.vive) shares the phase calculation
across these waveforms and computes samples in the negotiated FLTP or DBLP
precision.

[frame.vive](frame.vive) converts the live decibel option to an amplitude,
selects in-place or separate output, distributes channels across FFmpeg slice
workers and advances the shared sample clock once per processed frame.
Timeline bypass is handled by FFmpeg's existing generic filter support. The
native adapter supplies AVFrame services and the thread pool. Surface evaluates
the gain with the platform `exp`.

Build both registered variants from the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.denorm.build stock --out /tmp/denorm --archive ffmpeg.tar.gz
python3 -m avfilter.denorm.build vive --out /tmp/denorm --archive ffmpeg.tar.gz
python3 -m avfilter.denorm.check /tmp/denorm/stock/ffmpeg /tmp/denorm/vive/ffmpeg
```

The check compares PCM, FRAMECRC timestamps, runtime commands and shared
inputs with stock. Silence provides an independent waveform oracle. A
libavfilter graph also keeps a reference to its input and compares the output
for every combination of waveform, sample precision and IEEE rounding mode,
including signed zeros, subnormals, NaN payloads and frame metadata.
