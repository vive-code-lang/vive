# Matroska track metadata

Surface interprets ARIB caption profiles, exact WebVTT stream roles and BlockAdditionMapping entries in the registered Matroska demuxer. Dolby Vision mappings pass their configuration to the shared ISO configuration reader. FFmpeg retains its stream and side-data ownership.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/track_metadata/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/track-metadata" --report "$WORK/track-metadata.json"
```

Add `--samples fate-suite/mkv` for upstream Dolby Vision, VP9 HDR10+ and compressed subtitle media. The M5 reader matched 90 public file and pipe reads, including strict mapping refusals. All 4,948 direct native callback inputs agreed on return codes, profile and disposition, remaining private bytes, log level and message, and published side-data bytes at release and under AddressSanitizer/UndefinedBehaviorSanitizer.
