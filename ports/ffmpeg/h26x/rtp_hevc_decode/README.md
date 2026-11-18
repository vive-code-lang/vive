# HEVC over RTP

The registered H265 payload handler uses Surface to read RFC 7798 payload headers, select single, aggregated and fragmented NAL units, reconstruct fragment headers and handle decode-order fields. Its SDP reader accepts the profile, framesize and parameter-set attributes and assembles decoder extradata in VPS, SPS, PPS, SEI order. FFmpeg supplies the shared H.26x aggregation, fragment and SDP parameter-set services. The demuxer owns sequence reordering and RTP timestamp conversion. [Packet handling](packet.vive) · [SDP fields](sdp.vive) · [Pinned original](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/rtpdec_hevc.c)

Run from the repository root with the FFmpeg 8.1.1 archive and FATE sample directory.

```sh
port=ports/ffmpeg/h26x/rtp_hevc_decode
build=/tmp/vive-rtp-hevc
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
  "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit" \
  "$samples/hevc-conformance/WPP_B_ericsson_MAIN10_2.bit" \
  "$samples/hevc-conformance/DSLICE_B_HHI_5.bit"
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

The client obtains H265 from the libavformat registry. It compares callback status, packet bytes, flags and timestamps, extradata, dimensions and diagnostics. Controls exercise all 64 payload types, malformed and missing fields, allocator refusals, reorder and sequence wrap. Three FATE streams travel through FFmpeg’s RTP demux context in memory, with and without decode-order fields. Each reassembled Annex B stream is compared with the original NAL units and decoded by FFmpeg. On Apple M5 Max the two builds matched on 5,982 events, 3,540 diagnostics, six reassembled streams and 316 decoded frames. All 178 configured HEVC FATE reports also passed.

### Registered sender and receivers

Enable `rtp-h26x-encode`, `rtp-avc-decode` and `rtp-hevc-decode` together. The stock and candidate builds need RTP output, RTP and SDP input, and the AVC and HEVC elementary-stream demuxers, parsers and decoders.

```sh
python3 "$port/loopback.py" "$stock" "$candidate" \
  --h264 "$samples/h264-conformance/BA1_FT_C.264" "$samples/h264-conformance/CABA1_SVA_B.264" "$samples/h264-conformance/BAMQ1_JVC_C.264" \
  --hevc "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit" "$samples/hevc-conformance/WPP_B_ericsson_MAIN10_2.bit" "$samples/hevc-conformance/DSLICE_B_HHI_5.bit"
```

On M5 Max, six conformance streams at two payload capacities produced 17,461 identical RTP datagrams. The receivers matched on packet bytes, flags and timestamps, and their decoded output matched 1,008 original frames across the twelve runs. The combined build also passed all 384 configured H.264 and HEVC FATE reports.
