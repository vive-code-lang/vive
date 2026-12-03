# OpenSSL TLS and DTLS

Surface owns the handshake and alert handling, certificate setup, bounded PEM conversion, TLS I/O, DTLS MTU selection, SRTP exporter and ownership of attached UDP sockets. The adapter binds OpenSSL's BIO callbacks and calls its cryptographic and X.509 APIs.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-openssl` in the candidate for [`libavformat/tls_openssl.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/tls_openssl/check.py "$OUT"` connects stock and checked endpoints in both directions. It verifies that blocked reads can resume, large DTLS writes respect the negotiated MTU, both peers derive the same SRTP material, and an externally owned UDP socket survives a DTLS close. The public PEM cases compare bounded outputs and errors, then use an independent OpenSSL command to validate each generated P-256 key, self-signed certificate, lifetime and fingerprint. The tests keep generated keys in a temporary directory and omit them from transcripts.

`python3 ports/ffmpeg/avformat/protocols/tls/check.py "$OUT"` exercises the shared transport and adds real FFmpeg CLI streams, trusted peers and certificate rejection.
