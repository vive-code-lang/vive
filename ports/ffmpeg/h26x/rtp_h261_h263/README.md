# H.261 and H.263 RTP senders

`--enable-libvive-rtp-h261-h263` installs three packet formats in FFmpeg’s RTP muxer.

- H.261 uses a four-byte header and looks backward for a group-of-blocks boundary when splitting a picture. It preserves FFmpeg’s warning when the split falls inside a group.
- H.263 under RFC 4629 replaces a leading zero pair with the P bit and uses a two-byte header.
- H.263 under RFC 2190 sends a mode A packet at a picture or group header. Mode B carries the encoder’s quantizer, macroblock address and motion predictors when the split falls inside a group. When a macroblock starts partway through a byte, adjacent packets share its boundary byte.

Surface chooses the splits, header fields and markers. FFmpeg supplies the transport, diagnostics and the native bit writer for mode B. The bit writer preserves how each FFmpeg build serializes signed predictors. At header-only MTUs a packet must still consume input. RFC 4629 can send a compressed pair of zero bytes at such an MTU. [Pictures and groups](picture.vive) · [RFC 2190](rfc2190.vive) · [Shared packet operations](wire.vive)

```sh
port=ports/ffmpeg/h26x/rtp_h261_h263
build=/tmp/vive-rtp-legacy
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
  "$samples/mpeg4/resize_up-down.h263" "$samples/mpeg4/resize_down-up.h263" \
  "$samples/mpeg4/xvid_vlc_trac7411.h263"
```

The control compares complete RTP datagrams, sequence numbers, timestamps, markers, counters and warnings. Inputs include six frames from each stock encoder, the H.263 encoder’s macroblock side data, three FATE streams and constructed split boundaries. On Apple M5 Max, 409 streams and 40,038 datagrams matched FFmpeg 8.1.1, including 1,178 mode A and 17,029 mode B packets. Three further checks cover MTUs with no room for picture data.
