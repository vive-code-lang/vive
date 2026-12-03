# UDP and UDPLite

FFmpeg registers the same read, write and close functions for both datagram protocols. `socket.vive` applies the option defaults and URL overrides in their original order, selects the bind address and multicast memberships, and controls queue creation, startup and teardown. `endpoint.vive` handles changes to the remote peer on a live socket. `filters.vive` resolves include and exclude lists through FFmpeg's resolver and token API. It compares IPv4 and IPv6 addresses independently of their port numbers.

`datagram.vive` implements direct and queued packet transfers. A short read consumes the rest of its datagram. A queued reader returns available data before a pending worker error. A paced writer drains its queue on close. The Surface worker controls socket waits, bitrate scheduling, cancellation points, locking and wakeups. The native adapters provide the socket ABI, FFmpeg's FIFO and allocator, clocks, mutexes and thread creation. The native `URLProtocol` registrations continue to expose no seek callback.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-udp` in the candidate for [`libavformat/udp.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/udp/check.py "$OUT"` on a stock and Surface build pair. The checker exchanges packets with independent loopback peers over IPv4 and IPv6, tests multicast and source-specific multicast, checks FIFO loss and teardown behavior, changes connected destinations, and captures an actual `ffmpeg` stream-copy datagram. It exercises a working UDP-Lite kernel when available and records the actual kernel and FFmpeg errors otherwise.
