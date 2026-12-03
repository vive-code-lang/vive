# Matroska EBML schema traversal

FFmpeg describes Matroska elements with tables containing the element ID,
type, native field offset, default value and child schema. With
`--enable-libvive-mkv-schema`, the registered demuxer uses Surface to look
up each field and remember the position of indexed top-level elements.
SeekHeads and Tags can occur at several positions. [Table lookup](table.vive)

The same schema initializes scalar and string defaults when opening a master
element and releases its strings, reference-counted buffers and nested lists
when closing it. The native adapter supplies struct fields and FFmpeg's
allocators. Recursive visits reenter the Surface walker through the native
ABI with the child schema and its original record address. [Walker](walk.vive)

The public test covers repeated seek heads, nested and empty tags, multiple
attachments and damage at different nesting depths on both files and pipes.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/schema/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/schema" --report "$WORK/schema.json"
```
