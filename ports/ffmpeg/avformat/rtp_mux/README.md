# RTP muxing and RTCP sender reports

`--enable-libvive-rtp-mux` installs Surface in FFmpeg’s registered RTP output format. It negotiates the payload type, selects the stream clock, sets packet capacity and codec-specific framing, and emits RTP headers, RTCP sender reports, source descriptions and goodbye packets. The registered packet writer handles PCM/G.726 sample alignment, MPEG audio fragments, transport-stream buffering, iLBC aggregation, and raw payloads. Other codec packetizers receive their original callback arguments. [FFmpeg 8.1.1 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/rtpenc.c) · [Stream setup](session/header.vive) · [RTP/RTCP wire](session/wire.vive) · [Packetization](packet.vive)

Two malformed capacity combinations have defined failure behavior. If the maximum payload cannot hold one byte-aligned sample group or a four-byte MPEG-audio fragment header plus one byte of data, the checked muxer returns `EINVAL`. The pinned loops can continue without consuming input in those cases.

From the Vive root, complete the [source and compiler setup](../../upstream/README.md#prepare-the-source-and-compiler) and keep `ARCHIVE` set to the pinned codeload archive.

```sh
pair=$(mktemp -d)
port=ports/ffmpeg/avformat/rtp_mux
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$pair"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$pair"
python3 "$port/check.py" "$pair/stock" "$pair/vive"
```

The direct test uses the original registered FFmpeg callbacks and AVIO storage with deterministic clocks and random seeds. It records delegated codec arguments, each wire datagram, buffer contents, sequence and timing state, status and diagnostics. On Apple M5 Max, 720 session configurations matched stock across 2,968 packet writes, 8,512 datagrams, 1,484 delegated codec calls and 11,718 diagnostics. Both impossible payload-size tests returned `EINVAL`.

A build combining the generic muxer, generic demuxer, AVC/HEVC sender, AVC receiver and HEVC receiver also passed 12 complete round trips. It produced 17,461 identical RTP datagrams, recovered 1,008 matching decoded frames and passed all 384 configured AVC and HEVC FATE cases. [Reproduce the loopback](../../h26x/rtp_hevc_decode/README.md#registered-sender-and-receivers)
