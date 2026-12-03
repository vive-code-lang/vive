# SRT URL protocol

[transport.vive](transport.vive) implements caller, listener and rendezvous connection setup. It applies pre-connect and post-connect options in order, drives libsrt's epoll readiness and interruptible timeout loop, retries resolved addresses, then transfers messages through the selected socket. The native adapter maps the option values to the installed libsrt ABI and calls socket, resolver, clock and poll services.

Rendezvous peers each bind the shared port on their own interface before connecting. Stock FFmpeg 8.1.1 tries to bind the peer's address. The checked provider asks the OS which local address routes to the peer and binds that address and port. Two IPv4 network stacks can therefore establish a simultaneous-open connection.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-srt` in the candidate for [`libavformat/libsrt.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/srt/check.py "$OUT"` against stock and checked binaries configured with `--enable-libsrt`, with the matching `srt` package discoverable through `pkg-config`. The checker uses independent libsrt peers for each sender/receiver and caller/listener combination, encrypted and plaintext traffic, stream IDs, IPv6 nonblocking reads, interruptions, configuration failures and a real `ffmpeg` capture. On hosts with a second loopback address it also exchanges rendezvous messages.
