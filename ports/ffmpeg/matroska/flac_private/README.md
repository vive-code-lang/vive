# Matroska FLAC private data

The registered Matroska demuxer takes a 34-byte STREAMINFO payload at byte eight, even when the first declared length is incorrect. It scans subsequent FLAC metadata through their declared sizes, including blocks after LAST. Vorbis comments can set the FFmpeg channel layout through the WAVEFORMATEXTENSIBLE channel mask. Invalid masks leave the current layout in place.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/flac_private/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/flac-private" --report "$WORK/flac-private.json"
```

Add `--sample fate-suite/mkv/flac_channel_layouts.mka` to include FFmpeg’s multistream channel-layout fixture. The direct native callback comparison on M5 matched 3,628 inputs at release and with AddressSanitizer and UndefinedBehaviorSanitizer. It covers both accepted and refused private spans, truncation, repeated comments, all block types, warning text, offsets and the preceding layout.
