# Public parser and packet clock

FFmpeg's public AVCodecParser API opens a registered elementary-stream parser, tracks timestamps as callers supply packet fragments, and publishes the metadata and byte count from each codec callback. Enable `--enable-libvive-parser-clock` to run these operations in Surface. [Public operations](lifecycle.vive) · [Packet and timestamp rules](clock.vive)

Opening selects the first matching registered parser, allocates its context and private storage, and calls its initializer. A failed initializer releases the storage. A successful open sets the public missing-value defaults. Closing calls the codec's optional close callback before releasing that storage. The C adapter exposes the native registry iterator, allocator and callback signatures.

The parse loop records a new packet once, even if a caller resubmits its unused remainder. It presents padded input at EOF, remembers the previous timestamps before looking up the next frame, and calls the codec parser. After the callback, it rereads the parser state, fills missing video metadata, publishes the frame boundary and returns the number of bytes consumed. A negative boundary can place the next frame in the preceding chunk while consuming zero bytes of the current input. [Native ABI](parser_clock_adapter.h)

FFmpeg's timestamp lookup can remove a matching packet descriptor. Fuzzy lookup keeps earlier state when no suitable DTS exists. The public parse loop and MPEG video's internal timestamp queries use the same implementation. The separate [frame assembly module](../parser_combine/README.md) retains or releases partial packet bytes.

Run these checks against paired builds of the [registered FFmpeg tools](../upstream/media_build.py).

```sh
python3 ports/ffmpeg/parser_clock/check.py "$BUILD/stock" "$BUILD/vive"
python3 ports/ffmpeg/parser_combine/check.py \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/parser-combine-check --samples "$FATE_SAMPLES"
```

The first check compares registry search, allocation failures, rejected initialization, callback order, EOF padding, and callback mutations to offsets and output metadata. The second compares real H.264, DNxHD and MPEG-2 output and timestamp histories across fragment sizes from one byte to a whole stream. With FATE samples it also exercises AAC, AC-3, FLAC, HEVC and MPEG-4, draining every buffered frame at EOF.
