# FFplay demux thread

The `ffplay-reader` provider replaces `fftools/ffplay.c::read_thread` in the registered FFplay executable. [select.vive](select.vive) opens the demuxer, matches explicit stream specifiers, selects the related video/audio/subtitle streams and opens their decoders. [loop.vive](loop.vive) handles read, seek, loop and EOF transitions. The reader reuses the registered startup presentation and pause providers. [packets.vive](packets.vive) selects each packet's destination and checks whether the queues can accept more data. The C adapters call the real demuxer, SDL condition variable and FFplay queues.

Build matched stock and registered FFplay with SDL2, Matroska, raw video, PCM, FLAC, PNG and SubRip support. Run the qualification from the repository root.

Use the variables from the [paired player setup](../README.md#build-and-compare).

```sh
python3 ports/ffmpeg/play/upstream/reader/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" --encoder "$STOCK/ffmpeg" \
  --sdl-prefix "$SDL_PREFIX" --out "$WORK/reader" --trace-packets --cover --events
```

The default comparison uses the built executables and records audio/video timestamps and checksums. `--trace-packets` relinks the same FFplay objects with an observer at the packet FIFO. It compares queue, serial, stream index, timing, flags, size and payload checksum, including subtitle and EOF packets. It also exercises a full queue and an AVIO failure. `--cover` adds an attached PNG front cover and, with tracing, a failed picture reference. `--events` delivers pause, resume, both seek directions and quit to the real SDL event loop. Their clock-relative seek positions are recorded separately for each run.
