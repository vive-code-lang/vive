# Matroska element parser

With `--enable-libvive-mkv-parser`, the registered demuxer runs the generic
`ebml_parse` state machine in Surface. It reads or resumes the current ID,
selects a schema row, reserves list storage, checks the element against its
parent, dispatches its payload and closes completed levels. A child of an
unknown-length master can end its parent without consuming the child's ID.
On a pipe, the parser tracks distance from the last known element to recover
from corrupt input. [Element state machine](element.vive)

AVIO supplies bytes, seek results and error codes. The schema, value and cue
providers supply their existing entry points. Each can be selected in the
combined build. The [registered adapter](mkv_parser_adapter.h) maps FFmpeg's
native records and diagnostics to these calls. [Schema traversal](../schema/) ·
[Value readers](../number/)

The public check compares files and pipes with finite and unknown masters,
invalid sizes, short skips, Void elements, extensions and stream
resynchronization. It checks decoded packet metadata and exact diagnostics.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/parser/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/parser" --report "$WORK/parser.json"
```
