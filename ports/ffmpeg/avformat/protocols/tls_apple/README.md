# Apple Secure Transport

Surface selects client or server credentials, imports PEM material, configures the peer name, drives the handshake, checks the peer trust decision and translates short I/O and platform errors. The adapter supplies FFmpeg transport and AVIO handles, Core Foundation objects, and the Security framework operations. The backend uses the shared FFmpeg TLS transport to open TCP.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Configure FFmpeg with `--enable-securetransport --enable-libvive-url-apple-tls`. Run `python3 ports/ffmpeg/avformat/protocols/tls_apple/check.py "$OUT"` on macOS with paired `stock` and `vive` builds and their provider `link` directory. The comparison uses local certificates and peers, reads and writes media through the FFmpeg CLI, and drives short reads, writes and failures through the two Secure Transport socket callbacks.
