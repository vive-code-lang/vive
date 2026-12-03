# URL contexts and unbuffered I/O

FFmpeg resolves an input name to a registered protocol and uses its URLContext
for unbuffered reads, writes, seeks and directory operations. Surface chooses
the protocol, parses inline subfile options, applies the inherited allow/deny
lists, owns resource lifetimes, and retries short or interrupted operations.
The FFmpeg bridge supplies its actual URLProtocol callbacks, AVOption stores,
allocations, clock, interrupt callback and ABI fields.

The buffered client adopts an open transport only after it has allocated its
buffer, constructed the AVIOContext and copied the lists. A failed adoption
leaves the transport with its caller. Accepted clients are released on
adoption failure. The lower-level retry procedure preserves datagram
semantics, including valid zero-length frames and nonblocking reads.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-context` in the candidate for [`libavformat/avio.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/url_context/check.py "$OUT"` with matching `$OUT/{stock,vive}` FFmpeg
configurations and the checked library under `$OUT/link`. The observer
compares callback order, propagated options, partial progress, interruption,
timeout, EOF and seek restoration. FFmpeg copies a real input, and FFprobe
compares its packet records. The client observer exercises flush and close
failures, file handles, directory traversal, accept and handshakes.
