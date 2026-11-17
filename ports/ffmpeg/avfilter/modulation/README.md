# Tremolo and vibrato

The registered FFmpeg `tremolo` filter multiplies each packed binary64
sample by an oscillator gain. `vibrato` uses a sine wave to read between
two samples in a per-channel delay line. Its input is planar binary64.

[Oscillator construction](oscillator.vive) preserves FFmpeg's frequency,
phase, depth and integer table sizing. The [sample workers](audio.vive)
wrap oscillator and delay positions across frame boundaries. The
[frame callback](frame.vive) reuses a writable frame or allocates another
one, and commits positions after every channel has finished.
FFmpeg provides the option and format negotiation, timeline, frame buffers
and output link. Native libm supplies sine. Surface uses ambient binary64
operations to round table sizes and split delays. Its interpolation and
gain expressions follow the native compiler's floating-point contraction settings.

The same oscillator module provides `ff_generate_wave_table` for FFmpeg's
chorus, phaser and flanger. It supports sine and triangle tables with S16,
S32, FLT and DBL elements, phase offsets, signed ranges, and the integer
API's rounding rule. The original filters call it through their normal ABI.

Stock FFmpeg 8.1.1 allocates vibrato's history with `av_malloc_array` and
reads it before the first ring has filled. Its startup samples can contain
allocator data. The Surface provider initializes that history to silence.
The differential test compares every subsequent sample, checks startup
against an independently computed silent delay, and compares all frame
timestamps and lengths. Tremolo has defined history from its first sample.

From the repository root, with the pinned source archive at `ffmpeg.tar.gz`:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.modulation.build stock --out /tmp/modulation --archive ffmpeg.tar.gz
python3 -m avfilter.modulation.build vive --out /tmp/modulation --archive ffmpeg.tar.gz
python3 -m avfilter.modulation.check /tmp/modulation/stock/ffmpeg /tmp/modulation/vive/ffmpeg
cc ports/ffmpeg/avfilter/modulation/check_frame.c /tmp/modulation/link/libvive_modulation.a -o /tmp/modulation/check_frame
/tmp/modulation/check_frame
cc -std=c11 -O3 -I/tmp/modulation/src-stock -I/tmp/modulation/stock \
  ports/ffmpeg/avfilter/modulation/check_table.c /tmp/modulation/stock/libavfilter/generate_wave_table.o \
  /tmp/modulation/link/libvive_modulation.a /tmp/modulation/stock/libavutil/libavutil.a -lm -o /tmp/modulation/check_table
/tmp/modulation/check_table
```
