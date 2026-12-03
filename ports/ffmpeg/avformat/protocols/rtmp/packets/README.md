# RTMP chunk streams and AMF0

[framing.vive](framing.vive) chooses among RTMP's four header formats using each chunk stream's preceding message. Reads retain the partially assembled payload when a chunk belongs to another stream. Writes encode the basic header for each continuation, including two- and three-byte stream IDs. The native adapter stores state in FFmpeg's existing packet structures and reads and writes through its URL API.

FFmpeg 8.1.1 writes a one-byte continuation marker even for large chunk stream IDs. This provider emits the full ID and supports a three-byte ID together with an extended timestamp in an 18-byte header. The upstream reader and the independent encoder agree on these bytes. [Adobe RTMP specification, section 5.3.1](https://rtmp.veriskope.com/pdf/rtmp_specification_1.0.pdf)

[amf.vive](amf.vive) encodes and reads command values, finds named object fields and walks nested AMF containers with an explicit stack. FFmpeg's bounded byte-reader behavior is preserved, including public cursor positions after truncated reads. Its debug dump uses the same checked traversal. The native boundary formats floating-point values and emits diagnostics.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../../libraries.md#choose-the-build). Select `--enable-libvive-rtmp-packets` in the candidate for [`libavformat/rtmppkt.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/rtmp/packets/check.py "$OUT"` on stock and checked FFmpeg directories. It compares the bytestream and field APIs on 870 inputs, compiles the upstream and checked debug dump paths, and exercises the chunk reader and writer through real file URLs.

Run `python3 ports/ffmpeg/avformat/protocols/rtmp/packets/peer.py "$OUT"` on builds with the FLV muxer and demuxer. A local peer signs both handshake layouts, checks client responses, sends invalid signatures, issues control and AMF commands, and verifies 13,230 PCM bytes in both publishing and playback.
