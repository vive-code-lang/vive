# AVC and HEVC RTP packetization

`--enable-libvive-rtp-h26x-encode` installs the Surface packetizer in FFmpeg’s registered RTP muxer. It reads Annex B and length-prefixed access units, aggregates small NALs, fragments large ones and sets the marker on the last packet of the access unit. AVC mode 0 sends individual NALs and drops oversized ones. The packetizer shares the format library’s start-code and length readers. FFmpeg supplies its AVIO transport, RTP header writer and counters. [Packetizer](packet.vive) · [FFmpeg bindings](rtp_h26x_encode_adapter.h) · [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/rtpenc_h264_hevc.c)

A fragment needs room for a payload byte after its two-byte AVC or three-byte HEVC header. With precisely that header capacity, FFmpeg 8.1.1 repeatedly emits empty fragments. The Surface packetizer drops the oversized NAL and continues with later NALs that fit.

```sh
port=ports/ffmpeg/h26x/rtp_h26x_encode
build=/tmp/vive-rtp-h26x
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
  "$samples/h264-conformance/CVWP1_TOSHIBA_E.264" "$samples/h264-conformance/HCBP2_HHI_A.264" \
  "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit" "$samples/hevc-conformance/WPP_B_ericsson_MAIN10_2.bit"
```

The control captures datagrams in memory from the actual RTP muxer. It compares payloads, marker bits, sequence numbers, timestamps, counters and debug messages on fragmented, aggregated, truncated and empty inputs. On Apple M5 Max, 768 comparisons matched across 15,911 datagrams and 731 sequence-number wraps. Two further cases cover the header-only payload capacities in Surface.
