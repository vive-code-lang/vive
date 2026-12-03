# Ogg FLAC stream mappings

The registered Ogg demuxer calls Surface for both FLAC mappings. The version-1 callback reads the identification packet, installs STREAMINFO, sets the stream clock and processes Vorbis comment updates. The legacy callback passes a complete frame to libavcodec's FLAC parser to discover its sample rate. The C adapter borrows FFmpeg's stream, packet and codec objects for each call.

Enable the provider with `--enable-libvive-ogg-flac`. The combined FFmpeg builder selects it automatically. Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/ogg/flac_mapping/check.py "$STOCK" "$CHECKED" --out "$WORK/flac-mapping"
```

The test exercises both original callback registrations, including malformed input, allocation failures, metadata changes and legacy streams.

With the official FFmpeg samples installed, run `make FATE_SAMPLES=/path/to/samples fate-ogg-flac fate-lavf-ogg` in each configured FFmpeg build. The chained-metadata targets check the demuxed metadata and the result of a stream copy against FFmpeg's checked-in reference.
