# OpenH264 adapter

The optional provider uses Surface to choose the encoder's profile, rate limits, slice mode, aspect ratio and color signaling. Surface drives initialization, header emission, layer selection, skips and packet publication. The decoder decides when to feed or drain, allocate or return without a picture. The C bindings connect FFmpeg's frames to Cisco's codec and logging callbacks. OpenH264 performs the actual H.264 compression and decompression.

The combined build detects the `openh264` pkg-config module. To compare both public codecs, run

```sh
python3 ports/ffmpeg/h26x/openh264/check.py "$OUT/stock" "$OUT/vive"
```

Each case encodes a moving input at two frame sizes. Annex B carries parameter sets in the stream, and fragmented MP4 uses global headers. The comparison covers forced keyframes, skipped pictures, packet contents, decoded pixels through end-of-stream, and conflicting slice options. Compare within a host using the same library version. Encoded bytes can vary across architectures.
