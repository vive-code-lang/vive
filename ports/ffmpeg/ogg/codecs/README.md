# Ogg codec mappings

`--enable-libvive-ogg-codecs` selects CELT, Dirac, OGM, Skeleton, Speex, Theora, Vorbis and VP8 in libavformat. Surface handles header classification, packet windows, stream timing and granule conversion. The controllers sequence allocation, header replacement, metadata updates and cleanup. Their C adapters project FFmpeg’s private fields and provide allocation, dictionary, logging and codec services. Both Dirac mappings and all four OGM mappings have registered callbacks.

The [registration tables](registration.vive) declare magic bytes, prefix lengths, header counts, granule rules and callbacks for all 15 Ogg mappings. The FLAC and Opus packages generate their own native initializers from those tables. The generic Vorbis comment reader and the common Ogg lacing routines are shared with their other callers.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.
Set `SAMPLES` to the [FATE sample directory](../../upstream/fate/README.md#add-the-official-samples).

```sh
python3 ports/ffmpeg/ogg/codecs/check.py "$STOCK" "$CHECKED" "$SAMPLES" "$WORK/ogg-codecs"
```

The report `$WORK/ogg-codecs/comparison.json` compares packet bytes, timestamps, metadata and seek results on files and real pipes. The inputs include identification retries, duplicate Skeleton references, OGM discontinuities, the old DirectShow prefix and compressed Dirac and Speex pictures or frames from original FFmpeg samples. The CELT callback preserves FFmpeg 8.1.1’s published codec parameters, including its handling of the unused frame-size field.

The packet calculations originate in the [retained Ogg providers](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf/ports/ffmpeg/ogg). Their notices are in `NOTICE`.
