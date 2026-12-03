# RTP, RTCP and SRTP

The `rtp` provider implements FFmpeg 8.1.1's paired UDP transport and the `srtp` protocol in Surface. It can use the checked UDP, URL-query, AES, HMAC and Base64 providers through their regular FFmpeg APIs.

- [Transport](transport.vive) opens the two ports, applies AVOptions and source filters, gives control packets priority, and routes outgoing media and control traffic. A peer can change its destination or reply to the source of the last packet. When the other port has yet to receive a packet, the transport infers its adjacent port. [Child URL construction](child.vive) preserves the option order and FFmpeg's bounded URL buffer.
- [Packet protection](cipher.vive) implements the RFC 3711 key schedule, AES counter mode, packet indexing and the four supported keying profiles. RTP includes the rollover counter in its authentication input. SRTCP has its own packet index and can authenticate clear data. [Wire layout](wire.vive) locates payloads after CSRCs and header extensions.
- [Secure URL callbacks](secure.vive) set up independent inbound and outbound keys, skip packets that fail authentication, and forward decrypted reads and encrypted writes over the paired transport.

The native adapters bind FFmpeg's URL, AVOption, crypto and allocation APIs and the platform socket and poll calls. The RTP pairing loop closes the first socket when its adjacent port is unusable. Stock 8.1.1 leaves that socket bound during the retry. Both implementations expose the resulting media and control descriptors through the same URL interface.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-rtp` in the candidate for [`libavformat/rtpproto.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/rtp/check.py "$OUT"` against a directory with pinned `stock/` and `vive/` builds. Enable the RTP muxer, PCM S16LE demuxer and decoder, PCM S16BE encoder, and the RTP, SRTP, UDP, pipe and Pro-MPEG protocols. The check runs the upstream FATE vectors, verifies RFC 3711 master-key derivation and independently computes HMACs. It also exercises live IPv4 and IPv6 peers, RTCP priority, retries, source-port inference, both secure directions, and actual audio muxing. Media and repair packets from the FEC child are checked against their source datagrams.
