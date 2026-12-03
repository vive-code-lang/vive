# URL options and percent decoding

`query.vive` implements the shared `ff_parse_opts_from_query_string`, `ff_urldecode_len`, and `ff_urldecode` behavior. FFmpeg's AVOption API supplies typed lookup and assignment. The checked parser owns name and value boundaries, ignored or rejected unknown keys, value-less booleans and `listen`, percent escapes, `+`, and mutation order when a later option fails.

The bounded decoder checks space for the raw input plus a terminator before writing. An invalid percent triplet is copied literally, including any `+` it consumes. Overlapping input and output use the shared overlap view so reads see earlier writes exactly as the original function does.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../../libraries.md#choose-the-build). Select `--enable-libvive-url-query` in the candidate for [`libavformat/utils.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/udp/query/check.py "$OUT"` compares output buffers, statuses, option values and diagnostics from the original C API against the checked implementation. The UDP protocol suite also exercises this parser through the command's normal input and output paths.
