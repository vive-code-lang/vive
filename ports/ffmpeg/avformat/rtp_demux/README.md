# RTP demuxing and RTCP

`--enable-libvive-rtp-demux` installs the Surface implementation of FFmpeg 8.1.1’s shared RTP demuxer. Every registered payload handler enters through this implementation. The demuxer negotiates handlers, maintains sequence statistics, unwraps timestamps, attaches sender reports, buffers out-of-order packets and generates RTCP feedback. FFmpeg provides AVPackets, side data, byte streams, network writes, clocks and SRTP cryptography. [Pinned upstream source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/rtpdec.c)

| Component | Responsibility |
| --- | --- |
| [Session](session.vive) | Handler lookup, stream clock and PCM settings, generic SDP fields, and packet/session lifetime |
| [Reordering](queue.vive) | Signed 16-bit sequence order, queue ownership, draining, and multi-packet outputs from codec callbacks |
| [Payloads and timestamps](payload/packet.vive) | RTP header and extension parsing, source validation and jitter, PTS, producer reference time and sender-report side data |
| [RTCP](rtcp/reports.vive) | Compound control packets, receiver reports, loss feedback, keyframe requests and NAT punch packets |

Run with the pinned FFmpeg source archive and a local FATE sample directory.

```sh
port=ports/ffmpeg/avformat/rtp_demux
build=/tmp/vive-rtp-demux
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive"
python3 "$port/payload/check.py" "$build/stock" "$build/link/libvive_rtp_demux.a"
python3 "$port/rtcp/check.py" "$build/stock" "$build/link/libvive_rtp_demux.a"
make -C "$build/vive" SAMPLES="$samples" fate-h264 fate-hevc
```

The direct comparison uses a deterministic arrival clock in both builds. It checks full packet data, side data, codec callback results, the reorder queue, sequence/jitter state, SRTP authentication refusals, allocation failures, SDP callbacks and diagnostic output. On Apple M5 Max, 96 sessions matched across 7,680 packet and queue operations, 557 service observations and 3,783 diagnostics. The payload control matched 16,384 operations and the RTCP control matched 12,288 operations. The [H.264/HEVC RTP loopback](../../h26x/rtp_hevc_decode/README.md#registered-sender-and-receivers) exercises the registered sender and both codec receivers in memory.
