# Shared socket operations

These procedures implement FFmpeg's network waits, listener and connection setup, address-family racing, multicast classification and HTTP proxy exclusions. TCP, UDP, RTP and the protocols above them continue to call the existing libavformat functions.

[poll.vive](poll.vive) distinguishes three FFmpeg timeout policies. Waiting on a descriptor starts its deadline after the first empty poll. Accept and connect count whole polling intervals and allow interruption between waits. Interruptible sleep uses the remaining time directly.

[race.vive](race.vive) interleaves the resolver's linked address list in place, preserving its original head. The connector starts up to three attempts and staggers new addresses by 200 milliseconds. It keeps the oldest deadline first, compacts failed attempts, closes losing sockets, and returns the successful descriptor. [socket.vive](socket.vive) handles socket setup and listener ownership. [proxy.vive](proxy.vive) scans comma- or space-separated host suffixes without copying the input.

The native adapters provide platform sockets, poll events, the monotonic clock, address structures, FFmpeg interrupt/customization callbacks and diagnostics. TLS library initialization, Winsock initialization and error translation stay at that platform boundary.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../../libraries.md#choose-the-build). Select `--enable-libvive-network-support` in the candidate for [`libavformat/network.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/network/support/check.py "$OUT"` against matching stock and checked builds. The checker exercises the pinned no-proxy FATE fixture, host suffixes, IPv4/IPv6 listener ownership, timeouts, cancellation and descriptor cleanup. A saturated local listen queue exercises concurrent address attempts without contacting an external server. The [TCP](../../tcp/check.py) and [Unix/Gopher](../check.py) tests cover the registered protocols.
