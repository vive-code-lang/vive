# Windows Schannel

Surface drives client and server handshakes, including fragmented handshake messages, renegotiation and shutdown. It buffers plaintext records, retains unsent ciphertext for nonblocking writes, and supplies FFmpeg's errors and transfer counts. The certificate workflow covers key generation, PKCS#8 import, certificate extensions, credential sources, bounded PEM output and SHA-256 fingerprints. The adapter calls SSPI, Wincrypt and CNG and maintains FFmpeg's handles.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Enable `--enable-schannel --enable-libvive-url-schannel` in a Windows FFmpeg build. Run `python3 ports/ffmpeg/avformat/protocols/tls_schannel/check.py "$OUT" --cc CROSS_CC --launcher WINE` with paired stock and checked Windows binaries. The test compares TLS streams and DTLS packets with local OpenSSL peers, exercises the SRTP exporter and public certificate APIs, and compares PEM line wrapping and truncated outputs at the Wincrypt boundary. Its output reports which operations the installed security provider supports.

The x64 MinGW qualification used Wine on Linux. Stock and checked FFmpeg clients transferred TLS and DTLS media. Both returned EINVAL when asked to set a 1,200-byte DTLS MTU, and both returned AVERROR_EXTERNAL for SRTP key export, certificate generation and the server credential path. Wine also accepted the test certificate with verification enabled. Native Windows certificate-store and successful server/exporter paths still need a Windows host.
