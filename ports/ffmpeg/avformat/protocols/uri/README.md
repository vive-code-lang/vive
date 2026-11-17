# URL components and resolution

Surface parses bounded components, chooses which parts of the base and
relative URL to keep, resolves path segments, and assembles authorities and
ports. The native adapter maps returned offsets into FFmpeg's URLComponents,
formats C varargs, queries the system IPv6 parser and handles overlapping
input and output. Resolution preserves local filesystem path components that
can traverse symbolic links.

Run `python3 check.py BUILD` against `BUILD/{stock,vive}` with the checked
archive in `BUILD/link`. On Apple Silicon and Linux x86-64 the original
`fate-url`, 23,835 component, join and resolution observations and 194 bounded
prefixes passed. A protected-page case supplies a non-NUL-terminated span.
The checked implementation also accepts a zero-size output without writing.
