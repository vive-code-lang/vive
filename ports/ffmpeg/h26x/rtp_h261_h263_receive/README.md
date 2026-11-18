# H.261 and H.263 RTP receivers

`--enable-libvive-rtp-h261-h263-receive` installs the H.261 static payload handler, the H.263 RFC 2190 static handler, and both named RFC 4629 handlers (`H263-1998` and `H263-2000`).

H.261 and RFC 2190 assemble a complete picture across packets. Surface checks whether a fragment can start buffering, joins partial bytes across packet boundaries, discards an unfinished picture when its timestamp changes, and returns the picture on the marker bit. RFC 2190 additionally recognizes modes A, B and C, publishes the key-frame flag, and remembers when a sender labelled newer packet syntax with the static payload type. RFC 4629 strips the optional VRC and redundant picture headers and restores the omitted start-code bytes. FFmpeg supplies packet allocation, dynamic AVIO storage, bit reads and diagnostics. [Picture assembly](assembly.vive) · [RFC 4629](modern.vive) · [Pinned original H.261 handler](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/rtpdec_h261.c)

```sh
port=ports/ffmpeg/h26x/rtp_h261_h263_receive
build=/tmp/vive-rtp-legacy-receive
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive"
```

The original and Surface handlers matched on 5,967 requests and 2,219 diagnostics on Apple M5 Max. The requests included timestamp changes, dropped fragments, all start/end bit offsets, malformed headers, format switching and 388 injected allocation failures. A build with both Surface RTP senders and receivers also matched eight in-memory round trips at two MTUs, covering 2,433 datagrams and 48 decoded pictures.
