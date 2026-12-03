# FFplay session lifetime

The `ffplay-session` provider runs FFplay 8.1.1's stream and decoder setup, teardown and process-exit decisions in Surface. [session.vive](session.vive) owns the player, its queues and SDL resources. [component.vive](component.vive) selects the decoder, configures its filters and audio clocks, and transfers its context to the decoder thread. The adjacent C headers access FFplay's concrete structures and call FFmpeg, SDL and the selected driver.

A session under construction has no read thread and its packet queues have no packets. On failure, Surface releases the FIFOs, SDL synchronization objects and frames that the constructors actually acquired. Once the read thread starts, normal close signals it, joins it, stops each decoder, and then destroys the queues. This distinction matters for the pinned native control. For example, if filename duplication fails, stock FFplay calls `av_fifo_read` on a null FIFO while closing the never-started session.

Build matching stock and registered FFplay binaries with SDL2, Matroska, raw video, signed-16 PCM and SubRip support. Run the lifecycle qualification from the repository root. The observer relinks each configured `ffplay.c` with the same native objects and records resource creation and release on the main thread.

Use the variables from the [paired player setup](../README.md#build-and-compare).

```sh
python3 ports/ffmpeg/play/upstream/session/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" --encoder "$STOCK/ffmpeg" \
  --sdl-prefix "$SDL_PREFIX" --out "$WORK/session"
```

The report retains stock signals on injected allocation failures and independently checks that the Surface session reports refusal and releases every acquired resource. The ordinary playback comparison is in the [reader qualification](../reader/check.py).
