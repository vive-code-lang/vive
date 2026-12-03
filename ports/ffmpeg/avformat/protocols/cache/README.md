# Temporary-file cache protocol

`cache.vive` tracks the caller's logical offset, the nested source offset and the cache file cursor independently. It coalesces adjacent extents only when they are contiguous both logically and physically. Reads can revisit cached data even when the nested stream cannot seek. For forward seeks it preserves the configured read-ahead limit, including unlimited reads to find the end of a stream.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-cache` in the candidate for [`libavformat/cache.c`](ffmpeg.patch).

The adapter supplies FFmpeg's ordered `AVTree`, temporary file operations and the nested URL callbacks. `python3 ports/ffmpeg/avformat/protocols/cache/check.py "$OUT"` compares both registries' bytes, seek positions, errors and hit/miss counts on regular files, pipes and unseekable data URLs. It also checks the real `ffmpeg` pipe-to-pipe command across multiple input chunks.
