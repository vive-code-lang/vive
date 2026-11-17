# FFplay audio

Enable `--enable-libvive-ffplay-audio` in a normal FFmpeg build with SDL2. The Surface audio thread decodes frames, decides when to rebuild its filter graph, drains the shared filter pump into the playback queue, and assigns timestamps and durations. The filter graph negotiates packed signed 16-bit audio with SDL. Device selection retries the supported channel layouts and sample rates in FFplay's order. The C adapters call SDL and libav functions and access their native structures.

Run the differential against two configured builds and an FFmpeg executable with the Matroska, rawvideo, PCM and SRT input support used by the fixture.

```sh
python3 ports/ffmpeg/play/upstream/audio/check.py \
  --stock /path/to/stock/ffplay --vive /path/to/checked/ffplay \
  --encoder /path/to/ffmpeg --sdl-prefix /path/to/SDL2 --out /tmp/ffplay-audio
```

The check compares every queued PCM byte, timestamp, duration, position, and packet serial. It exercises stream selection, seeking, resampling, device retries and errors with SDL's dummy driver. It also compares FFplay's treatment of packed and planar formats across channel counts, including mono.
