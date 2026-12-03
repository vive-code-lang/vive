# FFplay events and controls

The configured FFmpeg 8.1.1 player runs its main event loop in [events.vive](events.vive). SDL supplies events, clocks and window operations. Surface decides when to refresh, when to sleep, which controls apply, and how a key, click or drag changes playback.

- [control.vive](control.vive) handles pause, single-step, mute, volume, fullscreen, display mode and the `-x`/`-y` options. Volume follows the caller’s floating-point rounding mode.
- [cycle.vive](cycle.vive) selects audio, video and subtitle streams from the current program, then asks FFplay to close and open the chosen codecs.
- [seek.vive](seek.vive) translates relative, chapter and pointer movement into timestamp or byte requests, preserves a pending request, and wakes the demux thread.

Build a stock player and a checked player using the upstream harness. The `ffplay-events` package installs the checked archive and enables `--enable-libvive-ffplay-events`. It composes with the [presentation and filter callbacks](../../registered/README.md). The two players should use the same FFmpeg options, SDL2 and decoders. The control fixture uses Matroska, raw video, PCM audio and SubRip subtitles.

Use the variables from the [paired player setup](../README.md#build-and-compare).

```sh
python3 ports/ffmpeg/play/upstream/reader/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" --encoder "$STOCK/ffmpeg" \
  --sdl-prefix "$SDL_PREFIX" --out "$WORK/media"
python3 ports/ffmpeg/play/upstream/events/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" --sdl-prefix "$SDL_PREFIX" \
  --media "$WORK/media/streams.mkv" --out "$WORK/controls"
```

The first command compares decoded audio and video through the ordinary player. The second rebuilds each configured `ffplay.c` with the same SDL observer. It drives keyboard and mouse events during playback, cycles streams in multi-program inputs, and exercises both volume keys at every SDL volume in all four rounding modes. Seek cases compare positions, flags, demux wakeups and diagnostic text. SDL’s dummy drivers keep both commands headless.
