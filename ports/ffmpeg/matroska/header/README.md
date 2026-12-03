# Matroska document header

The registered Matroska/WebM demuxer reads the EBML document, validates its versions, finds the first segment, resolves deferred metadata, and publishes the streams, attachments, chapters, duration and timestamps from Surface. The interface to libavformat keeps the original stream, packet and dictionary ownership. Track codec setup, EBML parsing, SeekHead, tags and indexes are calls to their respective providers.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/header/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/header" --report "$WORK/header.json"
```

The check reads complete, partial, unsupported and unknown EBML documents, mixed attachments, chapter ordering and timing through normal files and pipes.

On M5, 540 calls to the pinned 8.1.1 header callback agreed on status, remaining input, stream state, metadata, attachments, chapter order and floating-point flags. A second 540 calls on defined inputs matched with AddressSanitizer and UndefinedBehaviorSanitizer. The normal FFmpeg tools matched all 44 focused reads, 3,056 packet comparisons and 432 public seeks.
