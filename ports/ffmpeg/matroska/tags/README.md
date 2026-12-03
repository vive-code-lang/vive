# Matroska tag metadata

The registered demuxer converts nested Matroska tags to FFmpeg dictionaries.
Surface resolves each tag's attachment, chapter or track UID, or applies a
global target prefix. Child tags extend the parent key. The language can add
a second key, and a default value can be recorded at both the unsuffixed key
and the language-specific key. The builder writes into FFmpeg's 1024-byte
key buffer and preserves its truncation and NUL termination.
[Metadata traversal](metadata.vive)

The public test compares Unicode and default languages, nested keys, mapped
names, long names, duplicates and missing target diagnostics via files and
pipes.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/tags/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/tags" --report "$WORK/tags.json"
```
