# TLS transport

TLS and DTLS backends share `transport.vive` to select their underlying connection. It applies URL options, creates direct and HTTP CONNECT routes, configures the UDP port and MTU for DTLS, and reads bounded certificate material from any FFmpeg URL.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-tls` in the candidate for [`libavformat/tls.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/tls/check.py "$OUT"` records the selected protocol and server-observed bytes for TCP, UDP and CONNECT routes. It also exercises listener sockets, proxy overrides, bounded certificate text, trusted and rejected peers, and TLS input to the actual FFmpeg CLI. The UDP routing cases exercise the transport beneath DTLS. Each backend owns separate handshake and encryption tests.
