# RIST URL protocol

[transport.vive](transport.vive) configures librist senders and receivers, applies the URL and AVOption settings, preserves packet boundaries, and releases each borrowed receive block. It handles authentication requirements, recovery buffers, FIFO overruns and librist errors. The native adapter binds those operations to librist and FFmpeg.

Two fixes affect callers. Stock FFmpeg 8.1.1 copies the whole received datagram even when its caller supplies a shorter buffer. The checked callback writes and returns the available prefix. Stock also turns a successful librist teardown into an external error. The checked close returns zero on success.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-rist` in the candidate for [`libavformat/librist.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/rist/check.py "$OUT"` with matching stock and checked FFmpeg builds configured with `--enable-librist` and librist discoverable by `pkg-config`. The tests use independent native senders and receivers, simple and main profiles, plaintext and AES-128, short reads and a real three-packet `ffmpeg` capture.
