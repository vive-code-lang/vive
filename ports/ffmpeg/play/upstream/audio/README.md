# FFplay audio

Enable `--enable-libvive-ffplay-audio` in a normal FFmpeg build with SDL2. The Surface audio thread decodes frames, decides when to rebuild its filter graph, drains the shared filter pump into the playback queue, and assigns timestamps and durations. The filter graph negotiates packed signed 16-bit audio with SDL. Device selection retries the supported channel layouts and sample rates in FFplay's order. The C adapters call SDL and libav functions and access their native structures.

Run the differential against two configured builds and an FFmpeg executable with the Matroska, rawvideo, PCM and SRT input support used by the fixture.

Use the variables from the [paired player setup](../README.md#build-and-compare).

```sh
python3 ports/ffmpeg/play/upstream/audio/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" \
  --encoder "$STOCK/ffmpeg" --sdl-prefix "$SDL_PREFIX" --out "$WORK/audio"
```

The check compares every queued PCM byte, timestamp, duration, position, and packet serial. It exercises stream selection, seeking, resampling, device retries and errors with SDL's dummy driver. It also compares FFplay's treatment of packed and planar formats across channel counts, including mono.
