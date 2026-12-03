# GnuTLS streams and datagrams

Surface owns the TLS and DTLS session negotiation, credential source selection, peer verification, nonblocking I/O, datagram size clipping and FFmpeg error translation. GnuTLS supplies records, cryptography and X.509 operations. Generated certificates use the library's medium-strength ECDSA choice. Their SHA-256 fingerprints use the same Surface formatting procedure as the OpenSSL backend.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Enable `--enable-gnutls --enable-libvive-url-gnutls`. Run `python3 ports/ffmpeg/avformat/protocols/tls_gnutls/check.py "$OUT"` with sibling `stock`, `vive` and `link` directories. The stock and checked endpoints cross-connect in both directions with TLS, DTLS, in-memory credentials and externally owned UDP. Each DTLS pair compares its exported SRTP key material and checks packet clipping. The material cases independently verify key ownership, lifetime, signature identity and fingerprint of generated certificates, then compare FFmpeg's return codes and buffers across valid and malformed inputs.

The checked client can attach an external UDP socket with no configured hostname. It omits SNI in that case. A supplied verification hostname enables certificate-name verification through the same path as an ordinary connection.
