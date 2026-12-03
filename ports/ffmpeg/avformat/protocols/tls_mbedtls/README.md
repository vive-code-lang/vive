# Mbed TLS transport

The Surface session controls TLS and DTLS setup, verification, handshake
retries, SSL record I/O, and external UDP ownership. Its certificate procedures
make or read a P-256 identity and format a SHA-256 fingerprint. Mbed TLS
performs the TLS wire protocol, public-key operations and TLS PRF.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-mbedtls` in the candidate for [`libavformat/tls_mbedtls.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/tls_mbedtls/check.py "$OUT"`
with stock and checked Mbed TLS FFmpeg builds. Add `--srtp` when the library
has `MBEDTLS_SSL_DTLS_SRTP`. The peer checks negotiate real sessions in both
directions across builds. They compare exported SRTP key material inside the
secure channel and exercise externally supplied sockets, malformed
credentials, public PEM buffers, FFmpeg reads and FFmpeg writes.

The checked reader remembers a peer's TLS close notification. A second read
can return EOF while the peer waits for the client's reciprocal close. The
certificate loader copies both PEM strings to the caller on success, uses their
actual lengths when parsing, and releases each parsed certificate. A DTLS
protection profile retained by Mbed TLS stays live through a delayed handshake.
