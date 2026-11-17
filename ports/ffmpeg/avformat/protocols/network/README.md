# Network URL protocols

`unix.vive` controls Unix socket connection, listening, blocking or nonblocking transfers, packet sizing, EOF and cleanup. Its adapter maps the host's socket types and performs system calls. A zero-length datagram returns zero. A stream that reaches EOF returns FFmpeg's EOF code. A listener that finds the requested address already in use leaves that socket in place.

`gopher.vive` selects TCP or TLS, sets the default port, validates the Gopher item type and formats the selector sent to the peer. It preserves the pinned FFmpeg rule that opens the connection before rejecting an invalid selector. FFmpeg's URL helpers still split the authority and open the lower transport.

Run `python3 ports/ffmpeg/avformat/protocols/network/check.py BUILD` on a `stock` and `vive` pair. The probe uses local Unix peers, a TCP server and, when available in both configurations, a temporary TLS server. M5 qualification built both binaries with `--enable-network --enable-securetransport`. The test checks both the selector the remote peer receives and the bytes delivered by registered callbacks and `ffmpeg`.
