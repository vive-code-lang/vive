# URL components and resolution

Surface parses bounded components, chooses which parts of the base and
relative URL to keep, resolves path segments, and assembles authorities and
ports. The native adapter maps returned offsets into FFmpeg's URLComponents,
formats C varargs, queries the system IPv6 parser and handles overlapping
input and output. Resolution preserves local filesystem path components that
can traverse symbolic links.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-uri` in the candidate for [`libavformat/url.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/uri/check.py "$OUT"` against `$OUT/{stock,vive}` with the checked
archive in `$OUT/link`. On Apple Silicon and Linux x86-64 the original
`fate-url`, 23,835 component, join and resolution observations and 194 bounded
prefixes passed. A protected-page case supplies a non-NUL-terminated span.
The checked implementation also accepts a zero-size output without writing.
