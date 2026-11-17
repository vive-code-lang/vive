# FFmpeg audio sources

FFmpeg registers `anullsrc`, `sine` and `anoisesrc` with their original
options and FFmpeg-owned frame buffers. Their Surface code shares format
selection, duration conversion and the delivery loop in [source.vive](source.vive). It
handles downstream demand, short final frames, EOF, allocation failure,
timestamps and ownership transfer. FFmpeg initializes a new audio buffer to
the negotiated format's silence, including unsigned 8-bit silence.

[sine.vive](sine.vive) builds the integer sine table by bisecting chords and
normalizing them with Newton iteration. It preserves FFmpeg's fractional
phase carry and beep duty cycle across any frame boundaries. FFmpeg evaluates
the user's frame-size expression. The phase initializer calls the target's `fmod` through a typed Core expression.

[noise.vive](noise.vive) expands an explicit seed with the Vive standard
library's MD5, advances the lagged Fibonacci ring, and implements the white,
pink, brown, blue, violet and velvet filters. FFmpeg supplies system entropy
when the user asks for a random seed.

Run these commands from the repository root with the pinned FFmpeg 8.1.1
source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.signal_sources.build stock --out /tmp/signal-sources --archive ffmpeg.tar.gz
python3 -m avfilter.signal_sources.build vive --out /tmp/signal-sources --archive ffmpeg.tar.gz
python3 -m avfilter.signal_sources.check /tmp/signal-sources/stock/ffmpeg /tmp/signal-sources/vive/ffmpeg
cc ports/ffmpeg/avfilter/signal_sources/check_source.c /tmp/signal-sources/link/libvive_signal_sources.a -o /tmp/signal-sources/check-source
/tmp/signal-sources/check-source
```

The registered checks compare PCM bytes and FRAMECRC records. Cases exercise
fractional and aliased frequencies, beep periods, dynamic and refused
expressions, finite and unlimited durations, six seeded noise colors, three
silence layouts and the final partial frame. The shell test injects an
allocation and generation failure and checks their ownership and status.
