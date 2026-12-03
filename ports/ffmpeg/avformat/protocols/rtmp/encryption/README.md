# RTMPE handshake and encryption

[digest.vive](digest.vive) locates the handshake signature and authenticates either the whole packet or the two ranges surrounding that signature. [keys.vive](keys.vive) selects the peer's public value from either handshake layout, derives separate RC4 keys for sending and receiving, and encodes the XTEA and Blowfish signature blocks. [transport.vive](transport.vive) chooses TCP or the HTTP tunnel, handles nonblocking reads, and advances both keystreams before encrypted traffic begins.

[dh.vive](dh.vive) manages FFmpeg's Diffie-Hellman key objects. It checks that a peer value belongs to the correct subgroup and falls between 2 and the prime minus 2. It serializes the shared secret as a fixed-width, zero-padded network integer. The selected platform big-number library supplies modular arithmetic and secure randomness. FFmpeg's existing HMAC, XTEA, Blowfish, and RC4 APIs supply their primitives.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../../libraries.md#choose-the-build). Select `--enable-libvive-rtmpe` in the candidate for [`libavformat/rtmpdigest.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/rtmp/encryption/check.py "$OUT"` against a stock/checked pair with RTMPE enabled. It checks FFmpeg's published Diffie-Hellman vectors, signature transforms, and HMACs. A local peer derives its own shared secret and exchanges encrypted packets in both directions. Cases cover both public-key placements and the 1,536-byte RC4 discard. The dedicated M5 run used GMP and the Xeon run used OpenSSL.

`python3 ports/ffmpeg/avformat/protocols/rtmp/encryption/peer.py "$OUT"` plays
and publishes 15 audio packets through TCP and the HTTP tunnel. Its peer computes
the DH secret and both RC4 streams independently and verifies all 13,230 PCM
bytes. The combined M5 and Xeon builds used OpenSSL. The stock publisher needs
per-packet flushing in the tunnel and an unchanged chunk size. The checked
publisher handles the peer's chunk-size update and flushes the final media and
teardown commands when it closes. Its encrypted writer keeps the caller's bytes
intact. Handshake signatures can be written into the packet they authenticate.
