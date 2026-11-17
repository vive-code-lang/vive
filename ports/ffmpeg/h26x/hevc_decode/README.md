# HEVC packet dispatch and frame delivery

`--enable-libvive-hevc-decode` connects the registered HEVC decoder’s receive callback to Surface. It drains queued frames before acquiring another packet, applies per-packet extradata and Dolby Vision configuration, and distinguishes a draining decoder from one waiting for input. Returning a frame also applies the caller’s film-grain metadata preference. [Receive loop](receive.vive) · [Public ABI](hevc_decode_receive.h)

An access unit first passes through FFmpeg’s shared H.26x splitter. Surface then handles EOS markers and recovery, Dolby Vision RPU payloads, parameter sets, SEI, and slices in packet order. It chooses which layers and picture types to decode, reports frame-thread progress and identifies the last NAL that must run before releasing the next frame thread. Invalid NALs follow the caller’s strict or tolerant error mode. The typed services call the parameter-set readers, slice header and coding-tree workers, frame creation and completion, Dolby Vision parser and hardware callbacks. [Access-unit and slice policy](packet.vive) · [Codec services](hevc_decode_packet.h) · [Pinned FFmpeg implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/hevcdec.c)

## Reproduce

Run from the repository root with the pinned FFmpeg archive and official FATE samples.

```sh
port=ports/ffmpeg/h26x/hevc_decode
build=/tmp/vive-hevc-decode
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
    "$samples"/hevc-conformance/{CONFWIN_A_Sony_1,DSLICE_A_HHI_5,LTRPSPS_A_Qualcomm_1,NoOutPrior_A_Qualcomm_1,RAP_B_Bossen_1}.bit
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

The public client submits packets with explicit boundaries and records send/receive status, timestamps, frame flags, side-data sizes and raw Dolby Vision metadata. It exercises frame-discard levels, repeated drains and flush/reuse, strict and tolerant decoding, frame threading, duplicate first slices, damaged extradata, and metadata changes between packets. For a sequence ending before a CRA picture, it also compares the original pictures to a legacy packet that puts an informational AUD before its leading EOS. The decoder retains the same reference-picture reset. The upstream FATE cases independently check decoded frames.
