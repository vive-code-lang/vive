# Buffered AVIO

FFmpeg's buffered byte API serves demuxers, muxers and callers that supply their
own read, write and seek callbacks. Build this provider with
`--enable-libvive-aviobuf`. It preserves the public `AVIOContext` and private
`FFIOContext` layouts, so the same caller can use either FFmpeg build.

| Surface module | Responsibility |
| --- | --- |
| `io.vive` | Buffered and direct transfers, refill, EOF, flush, data markers and callback ordering |
| `seek.vive` | In-buffer seeks, short forward and backward seeks, native seek fallback and size queries |
| `storage.vive` | Context initialization, buffer growth, retaining a probe or seek window, read limits and checksums |
| `dynamic.vive` | Dynamic, packetized and null output buffers, including reset, padding and ownership of returned bytes |
| `wire.vive` | Endian integers, variable-length integers, UTF-8/UTF-16, strings and line endings |
| `text.vive` | AVBPrint, formatted output, string arrays, options, indirect reads and time seeks |

C marshals the FFmpeg structures and invokes user callbacks, memory allocation,
byte copies and FFmpeg's dictionary, formatting and checksum APIs. The original
C entry points retained in the configured source are the two convenience
initializers, context allocation and release, and the three checksum wrappers
that choose a table for `av_crc`.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Run `python3 ports/ffmpeg/avformat/protocols/aviobuf/check.py "$OUT"` with paired
`$OUT/stock`, `$OUT/vive` and the provider's `$OUT/link` directory. The test
compares the exact callback arguments and order, public positions and errors,
and bytes delivered or retained. It covers short transfers, errors, seekback,
refills, checksums and callbacks that change the context during a transfer.
It also copies a 76,811-byte stream through FFmpeg and checks FFprobe's packet
count. The observer exercises the public buffers and primitive APIs directly.
