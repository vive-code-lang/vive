# RTMP sessions

FFmpeg's native RTMP transports share the session in `rtmpproto.c`. The
`url-rtmp` provider implements its client and server handshakes, connection
and publication setup, tracked invokes, commands, progress reports, FLV media
bridge and session cleanup in Surface. It also implements the separate
`ffrtmphttp` transport, which carries RTMP over persistent HTTP POSTs.

[handshake.vive](handshake.vive) implements the plain and signed handshakes.
[connect.vive](connect.vive), [commands.vive](commands.vive),
[invoke.vive](invoke.vive) and [replies.vive](replies.vive) handle the
bidirectional command exchange. [media.vive](media.vive),
[control.vive](control.vive) and [publish.vive](publish.vive) translate
between RTMP packets and the FLV byte stream. [auth.vive](auth.vive)
and [swf.vive](swf.vive) handle authentication retries and player
verification. [session.vive](session.vive) ties these steps to the registered
callbacks. Native adapters provide FFmpeg object storage, allocation,
logging and transport or library calls.

The separate [packet module](packets/) implements RTMP chunks and AMF.
[HTTP](../http/) supplies the HTTP and HTTPS lower transports. The optional
[librtmp adapter](../librtmp/) runs when FFmpeg selects the external library.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-rtmp` in the candidate for [`libavformat/rtmphttp.c`](ffmpeg.patch).

With upstream and checked builds in `$OUT/stock` and `$OUT/vive`, run

```sh
python3 ports/ffmpeg/avformat/protocols/rtmp/check.py "$OUT"
python3 ports/ffmpeg/avformat/protocols/rtmp/packets/peer.py "$OUT"
python3 ports/ffmpeg/avformat/protocols/rtmp/challenges.py "$OUT"
```

The first command tests RTMPT requests and crosses both FFmpeg binaries as
client and listener. The peer checks the wire protocol independently, including
both signed handshake layouts and invalid signatures. The challenge fixture
verifies Adobe and Limelight authentication digests and the full SWF token.
Build with zlib to exercise compressed players. RTMPE and RTMPTE delegate their
cipher and Diffie–Hellman operations to FFmpeg's cryptographic transport.
