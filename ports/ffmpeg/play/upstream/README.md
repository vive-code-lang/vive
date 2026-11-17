# The upstream FFplay player

These Surface modules run inside the pinned FFplay executable. FFmpeg supplies its configured codecs, demuxers and filters. SDL supplies events, audio devices and textures. FFplay exposes its native objects to Surface through small C adapters beside each module.

| Area | Surface owns |
| --- | --- |
| `application/`, `events/` | Startup, player options and help, renderer selection, key and mouse actions, seeking and stream changes |
| `reader/`, `session/` | Demuxing, packet routing, stream selection, decoder startup and teardown, and recovery from partial initialization |
| `queues/`, `decoder/` | Packet and frame lifetimes, queue generations, codec packet submission and frame draining |
| `filtergraph/`, `video/`, `display/` | Graph construction and rotation, filtered video and subtitle delivery, picture rectangles and texture uploads |
| `audio/`, `audio_decode/` | Audio filter changes, SDL device negotiation, resampling, queue delivery and synchronization |
| [Vulkan renderer](renderer/README.md) | Vulkan device creation, queue selection, frame transfer, image presentation and teardown |
| [Clock](../clock/), [refresh](../refresh/) and [playback](../registered/) | Frame deadlines, SDL callbacks, subtitle composition and waveform or spectrum visualization |

The combined build also uses the [startup](../read_startup/) and [pause](../read_pause/) providers. The signal handler exits the process. FFmpeg's interrupt callback reads the player's abort flag. The [standalone player](../README.md) has its own file-format and device support.

## Build and compare

Use the combined FFmpeg builder to get a stock executable and one with the Surface workers enabled. Supply the pinned archive and an SDL2 prefix. The FFmpeg configuration determines which demuxers, codecs, filters and display backends are available.

```sh
python3 ports/ffmpeg/upstream/media_build.py --mode both --ffplay \
  --archive "$FFMPEG_TARBALL" --sdl-prefix "$SDL_PREFIX" --out "$BUILD"

python3 ports/ffmpeg/play/upstream/check_components.py \
  --stock "$BUILD/stock/ffplay" --vive "$BUILD/vive/ffplay" \
  --sdl-prefix "$SDL_PREFIX" --out "$RESULTS/components"

python3 ports/ffmpeg/play/upstream/reader/check.py \
  --stock "$BUILD/stock/ffplay" --vive "$BUILD/vive/ffplay" \
  --encoder "$BUILD/stock/ffmpeg" --sdl-prefix "$SDL_PREFIX" \
  --trace-packets --cover --events --out "$RESULTS/streams"

python3 ports/ffmpeg/play/registered/check.py --build "$BUILD" \
  --sdl-prefix "$SDL_PREFIX" --work "$RESULTS/presentation"
```

The component checks relink each configured player's FFplay translation unit, keeping its compile flags and libraries. They compare packet ownership, timestamps, display geometry, actual SDL pixel readback, filtergraph order and filtered frames. Pass component names such as `queues filtergraph` to run a subset. The queue refusal cases count real objects across partial allocations.

The stream check exercises regular files, pipes, cover art, stream selection, seeks, EOF and read errors in the public executable. The presentation check compares decoded audio and pixels with stock, including pixels changed by bitmap subtitles. Its SDL dummy drivers allow both checks to run headlessly.
