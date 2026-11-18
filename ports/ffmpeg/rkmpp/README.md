# Rockchip MPP codecs

FFmpeg registers four decoders (H.264, HEVC, VP8 and VP9) and two encoders (H.264 and HEVC). Surface manages the [decode session](decode/) and the [encoder lifetime](encode/session.vive), including [configuration](encode/config.vive), [frame submission](encode/frame.vive) and [packet delivery](encode/packet.vive). The adapters connect those decisions to FFmpeg frames, DRM descriptors and MPP resources.

The combined Linux build discovers the Rockchip MPP SDK (1.3.8 or later) and libdrm through pkg-config. Use the same SDK and flags for both builds. When testing an SDK installed under a private prefix, add its include and library directories to the compiler and runtime search paths. Run both probes from the repository root.

```sh
python3 ports/ffmpeg/rkmpp/decode/check.py --stock "$STOCK" --vive "$VIVE"
python3 ports/ffmpeg/rkmpp/encode/check.py --stock "$STOCK" --vive "$VIVE"
```

Each probe links the public codec API from both builds, simulates the device calls, and compares binary transcripts. The decoder runs 72 sessions including delayed output, drain and frames retained across close. The encoder runs 72 sessions covering planar YUV, NV12 and DRM input, changing strides, global headers, timestamps, missing metadata, setup errors and drain. It uses real SDK frame and packet objects with the simulation allocator. These probes exercise the host interface. Device encoding, decoding and performance require Rockchip hardware.
