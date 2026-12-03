# SCTP URLs

The Surface procedures open SCTP associations, choose listening or connecting,
select the outbound stream, and expose the two-byte big-endian stream prefix
when `max_streams` is set. The adapter uses the platform's socket, poll, and
ancillary-message ABI.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-sctp` in the candidate for [`libavformat/sctp.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/sctp/check.py "$OUT"` against a
stock/checked build on a Linux kernel with SCTP enabled. The independent peer
sends and receives actual kernel SCTP stream IDs. The check also exercises both
directions through FFmpeg, short tagged reads and failed listening sockets.

The native reference has three observable edge cases on Linux with Clang 18.
Its tagged send hands `sendmsg` an ancillary buffer that is out of scope, which
can reject a valid stream. A short tagged read writes past its caller's buffer,
and a failed listener can leak its socket. The checked path keeps ancillary
storage alive, reports the short buffer, and closes the failed listener.
At orderly shutdown it returns `AVERROR_EOF` so FFmpeg can finish reading a
finite stream.
