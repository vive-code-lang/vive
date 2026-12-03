# Protocol registry

Surface traverses the configured URLProtocol table for the public iterators,
class lookup and allow/deny filtering. FFmpeg supplies its build-specific
function pointers, class objects, pattern matcher and result allocation.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-registry` in the candidate for [`libavformat/protocols.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/registry/check.py "$OUT"` with stock and Vive-enabled FFmpeg builds under
`$OUT/{stock,vive}` and the checked archive under `$OUT/link`. The observer
compares both iterator directions, the distinct exhaustion and restart rules,
and 81 allow/deny combinations. It also compares the real FFmpeg protocol
listing. On Apple Silicon it covered 26 registered protocols and on Linux x86-64
it covered 27. A separate build with all protocols disabled exercised an empty registry.

`python3 ports/ffmpeg/avformat/protocols/registry/coverage.py "$OUT/vive" --compare "$OUT/stock" --roundtrips` lists the
configured registration symbols and the public input and output names from both
FFmpeg and ffprobe. The roundtrips probe and extract WAV over HTTP through the
async and cache wrappers, route a data URI through tee to a file and MD5, and
read a subfile spanning two concatenated files. They require the `wav`, `s16le`
and `data` formats. Omit `--roundtrips` to inspect a different build profile.

The combined native RTMP and OpenSSL profile with AMQP, Blu-ray, RIST, SFTP,
SMB, SRT and ZeroMQ registered 47 schemes on Apple M5 (43 input, 36 output)
and 48 on Linux Xeon (44 input, 37 output). Linux also registered SCTP. Native
RTMP and external librtmp use alternative implementations for the same public
schemes. Each binary selects a single TLS backend. Android content uses the
Android platform profile.
