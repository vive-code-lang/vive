# HTTP, HTTPS and HTTP CONNECT

FFmpeg keeps its URLProtocol registrations, AVOptions and private layouts. The
`url-http` provider replaces the request, response and connection logic used by
`http`, `https` and `httpproxy`. File handles, transport reads and writes, TLS,
FFmpeg dictionaries, URL decomposition, zlib, clocks and cryptographic primitives
use their existing interfaces.

| Component | Source |
| --- | --- |
| Client sessions and persistent requests | [session.vive](session.vive) |
| Proxy selection, redirects, cache and retries | [route.vive](route.vive), [connect.vive](connect.vive), [proxy.vive](proxy.vive) |
| HTTP request, response and server handshake | [request.vive](request.vive), [header.vive](header.vive), [server.vive](server.vive) |
| Cookie scope, lifetime and serialization | [cookies.vive](cookies.vive) |
| Basic and Digest challenges and responses | [auth.vive](auth.vive) |
| Line framing, transfer coding, content decoding, ICY and seeks | [wire.vive](wire.vive), [stream.vive](stream.vive), [seek.vive](seek.vive) |

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-http` in the candidate for [`libavformat/http.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/http/check.py "$OUT"` on a build
with sibling `stock/`, `vive/` and `link/` directories. Both FFmpeg builds need
the data demuxer and muxer, pipe, HTTP, HTTPS with a TLS backend, and HTTP proxy.
Enable zlib in both to exercise gzip and deflate through the command. The test
starts temporary loopback servers and creates an ephemeral self-signed
certificate with the OpenSSL CLI. It checks each original caller object for
the expected Surface worker references before comparing bytes and callback
state with the pinned upstream build.

This implementation follows FFmpeg 8.1.1's HTTP protocol, copyright 2000–2001
Fabrice Bellard and contributors, and HTTP authentication, copyright 2010 Martin
Storsjö. The Surface translations and native adapters are LGPL-2.1-or-later.
