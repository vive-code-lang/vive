# Network URL protocols

`unix.vive` controls Unix socket connection, listening, packet sizing and cleanup. A listener that finds its requested address already in use leaves that socket in place. Unix and [TCP](../tcp/tcp.vive) share `socket.vive` for blocking or nonblocking reads and writes. A zero-length datagram returns zero. A stream that reaches EOF returns FFmpeg's EOF code.

`gopher.vive` selects TCP or TLS, sets the default port, validates the Gopher item type and formats the selector sent to the peer. It preserves the pinned FFmpeg rule that opens the connection before rejecting an invalid selector. FFmpeg's URL helpers still split the authority and open the lower transport.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-network` in the candidate for [`libavformat/gopher.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/network/check.py "$OUT"` on a `stock` and `vive` pair. The probe uses local Unix peers, a TCP server and, when available in both configurations, a temporary TLS server. M5 qualification built both binaries with `--enable-network --enable-securetransport`. The test checks both the selector the remote peer receives and the bytes delivered by registered callbacks and `ffmpeg`.

`python3 ports/ffmpeg/avformat/protocols/tcp/check.py "$OUT"` exercises TCP as a client, a single-client listener and a multi-client listener that accepts a separate child. It tests local binding, socket options, read/write timeouts, nonblocking reads, half-closing, the receive window and refused or malformed addresses. The host resolves addresses and invokes FFmpeg's parallel connector and platform socket operations.
