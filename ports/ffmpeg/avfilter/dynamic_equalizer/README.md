# Dynamic equalizer

The registered `adynamicequalizer` runs its detector, gain envelope and target filter in planar binary32 or binary64. It supports the five output modes, four detector shapes, three target shapes, threshold learning, adaptive detection and runtime option changes.

[Coefficient preparation](config.vive) reads the FFmpeg options once per frame and prepares the detector taps, target frequency and attack/release coefficients. [Detection](detector.vive) tracks filter delays and the adaptive peak queue. [The sample loop](samples.vive) updates the gain envelope and target filter for each channel. [Frame handling](frame.vive) allocates channel state, splits channels between FFmpeg workers and reuses writable input frames.

The adapter keeps FFmpeg's AVOption, AVFilterLink, AVFrame and threading interfaces. Both precisions use the same checked processing path. Audio planes retain their native sample representation, and each channel carries its delay and queue state across frames.

Build the candidate and compare it with stock FFmpeg 8.1.1 from the repository root.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.dynamic_equalizer.build vive \
  --archive /path/to/ffmpeg-8.1.1.tar.gz --out /tmp/vive-dynamic-eq
PYTHONPATH=ports/ffmpeg python3 -m avfilter.dynamic_equalizer.check \
  /path/to/stock/ffmpeg /tmp/vive-dynamic-eq/vive/ffmpeg
PYTHONPATH=ports/ffmpeg python3 -m avfilter.dynamic_equalizer.check_api \
  /path/to/stock/ffmpeg /tmp/vive-dynamic-eq/vive/ffmpeg
```

The command-line check compares decoded samples, timestamps and refused options. The linked libavfilter client changes detection and filter settings between frames, holds some inputs, transfers others and compares the resulting sample bits under all four hardware rounding modes. Its exceptional samples include negative zero, infinity and distinct signed NaNs.
