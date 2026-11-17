# Phaser, flanger and chorus

These filters read past samples at a delay selected by an oscillator. Each
row keeps the same state when FFmpeg splits the stream into different frames.

- [Phaser](phaser.vive) mixes feedback from a delayed sample, then advances
  the ring before writing the new value. Its packed and planar S16, S32, FLT
  and DBL formats share one row.
- [Flanger](flanger.vive) applies a separate phase offset to each DBL plane.
  It writes feedback first and interpolates the delayed sample linearly or
  quadratically.
- [Chorus](chorus.vive) mixes a variable number of independently modulated
  taps into each FLT plane. The tap records index one contiguous wave table.
  The request callback drains the remaining delay after EOF, including its
  final partial frame.

The filters use the [shared frame policy](../writable_frame.vive) for writable
inputs and replacement frames. FFmpeg supplies the AVFrame allocator, channel
storage, option registration, timestamp rescaling and downstream delivery.
The registered and standalone builds both use the checked
[wave table generator](../modulation/oscillator.vive). The host scans numeric
option prefixes with the same float conversion as FFmpeg.

Chorus rejects a parameter list that omits a value for an active tap.
Upstream can read past a shorter list when another list happens to have the
expected length. Longer lists retain their usable prefix where FFmpeg accepts
them. Phaser uses the host's [native conversion](../../../../core/std/native/float_to_int.vive)
for overflowing integer output.

From the repository root, set the archive path to the pinned FFmpeg 8.1.1
tarball.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.delay_modulation.build stock --out /tmp/delay-filters --archive ffmpeg.tar.gz
python3 -m avfilter.delay_modulation.build vive --out /tmp/delay-filters --archive ffmpeg.tar.gz
python3 -m avfilter.delay_modulation.check /tmp/delay-filters/stock/ffmpeg /tmp/delay-filters/vive/ffmpeg
```

The differential check compares PCM bytes, frame timestamps, durations and
checksums across sample formats, filter settings, split graphs and multi-frame
tails. It also compares refusal status and the diagnostic for malformed options.
