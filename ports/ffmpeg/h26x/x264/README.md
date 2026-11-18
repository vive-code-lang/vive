# Registered x264 encoder

Use the [combined builder](../../upstream/media.md) with `--gpl` and an x264 installation discoverable through pkg-config. Both arms use the same x264 library for H.264 compression. The FFmpeg wrapper uses Surface for [options](options/init.vive), [picture preparation](picture.vive), [live reconfiguration](reconfigure.vive), [NAL and extradata delivery](wire.vive) and [output ordering and lifetime](output.vive). FFmpeg lends its planes to x264 and transfers ownership of SEI payloads and macroblock maps. The host adapter binds those decisions to the SDK types and allocator.

```sh
python3 ports/ffmpeg/h26x/x264/check.py "$OUT/stock" "$OUT/vive"
```

On M5 Max and Xeon with x264 `31e19f92f00c7003fa115047ce50978bc98c3a0d`, the comparison exercised 17 command profiles and 96 encoder states. Its public client compared all packet bytes and reconstructed planes for 48 reordered pictures, changing aspect ratio and quality, overlapping regions of interest, video hints, captions, user SEI and opaque references. It also checked two malformed ROI refusals. Producer reference timestamps are compared for presence and size because their wall clocks differ between processes.
