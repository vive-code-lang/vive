# Audio measurements

The registered filters inspect PCM and forward the original frame with its timing
and samples. The FFmpeg host retains its public options, format negotiation,
frame storage, log sink and metadata dictionary.

- [Volume detection](volume.vive) counts every signed 16-bit sample in a
  histogram. At teardown it reports sample count, mean power, peak level and
  the loudest one-thousandth of the samples in whole-decibel bins. Long runs
  scale histogram counts before summing squared amplitudes.
- [Silence detection](silence.vive) classifies packed or planar S16, S32,
  float or double samples. It tracks silence across frames, rescales partial
  runs on sample-rate changes, and emits start, end and duration in sample
  order. Mono mode keeps a separate timeline for each channel.

The volume report uses the platform's `log10`. Both filters use the host's
floating-point rounding mode. For integer silence thresholds beyond the signed
sample range, upstream C leaves the cast undefined. For S16 the Clang-built
FFmpeg 8.1.1 worker on x86-64 uses the signed low halfword of its conversion,
while the AArch64 worker compares the full converted integer. Surface applies
that distinction at frame entry for out-of-range thresholds.

From the repository root, build a stock and a Surface-enabled FFmpeg with
the pinned FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.audio_measurements.build stock --out /tmp/audio-measurements --archive ffmpeg.tar.gz
python3 -m avfilter.audio_measurements.build vive --out /tmp/audio-measurements --archive ffmpeg.tar.gz
python3 -m avfilter.audio_measurements.check /tmp/audio-measurements/stock/ffmpeg /tmp/audio-measurements/vive/ffmpeg --native
```

The checks compare forwarded PCM, complete volume reports, ordered silence
messages, frame metadata and timestamps. [volume_population.c](volume_population.c)
seeds an actual filter context to exercise streams above 2³⁴ samples without
materializing hours of audio, under all four rounding modes. [silence_rate.c](silence_rate.c) keeps one
negotiated graph alive across three sample-rate changes to observe its state
and shared input buffers.
