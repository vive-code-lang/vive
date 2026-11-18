# Biquad audio filters

This provider implements FFmpeg's lowpass, highpass, bandpass, bandreject,
allpass, equalizer, biquad, bass, treble, lowshelf, highshelf and tiltshelf
filters. FFmpeg registers the existing names and options. Its build compiles
the generated Surface workers with the same CPU and floating-point options
as the rest of libavfilter.

- [configure.vive](configure.vive) interprets filter options, builds the taps
  (coefficients), normalizes and transforms them, and installs the negotiated
  precision. It also handles bypass, resets, live reconfiguration and storage
  allocation failures.
- [sections.vive](sections.vive) implements the seven filter topologies.
  [plane.vive](plane.vive) runs them on S16, S32, float or double samples and
  carries each channel's history across frames. The four entry points
  specialize the shared row for the negotiated sample and history widths.
- [frames.vive](frames.vive) schedules input and output, including the final
  short block. [channels.vive](channels.vive) applies the channel mask,
  reverse pass and cache updates. The native adapter supplies AVFrame storage,
  metadata, link status, thread slices, log output and libm calls.

Build stock and selected FFmpeg 8.1.1 executables from the repository root.
Set `archive` to the pinned FFmpeg source archive on your machine.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.biquads.build stock --out /tmp/biquads --archive "$archive"
python3 -m avfilter.biquads.build vive --out /tmp/biquads --archive "$archive"
python3 -m avfilter.biquads.check /tmp/biquads/stock/ffmpeg /tmp/biquads/vive/ffmpeg
```

Use `--filter lowpass` or `--precision s32 f32` to narrow the comparison.
The full check compares PCM bytes for all filter names, sample types and
topologies. It also checks timeline and block boundaries. A separate
exceptional-input comparison preserves every non-NaN output bit, including
the sign of zero, and reports how often the host compiler selected a
different NaN sign or payload during arithmetic. Copying a sample preserves
its bits.

The coefficient check creates registered filter graphs, captures the six
initial taps from FFmpeg's verbose log callback, and compares their final
binary64 and binary32 representations. It changes the rounding direction
and flush-to-zero setting in the probe process. The default runs 64 graphs.
Use `--full` to exercise all four coefficient bases with normalization on
and off (512 graphs).

```sh
python3 -m avfilter.biquads.check_coefficients \
  /tmp/biquads/src-stock /tmp/biquads/stock \
  /tmp/biquads/src-vive /tmp/biquads/vive --full
```
