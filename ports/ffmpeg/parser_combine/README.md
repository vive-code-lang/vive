# Elementary-stream frame assembly

FFmpeg parsers return a boundary relative to the current input chunk. A complete frame can borrow that chunk. If the parser needs more data, the combiner retains a prefix. A negative boundary means the previous chunk already contained bytes from the next frame. Those bytes must be carried forward, including the last eight bytes used by the parser's start-code registers.

Surface owns these transitions, emitted lengths, padding and cursor updates. FFmpeg lends the input and scratch spans, grows its parser buffer and returns the selected frame through its existing ABI. H.264, DNxHD, PNG, MJPEG, MPEG audio and other parsers all reach the checked implementation through the same `ff_combine_frame` symbol. [State transitions](combine.vive) · [Byte operations](storage.vive) · [FFmpeg adapter](parser_combine_adapter.h)

Run the following against paired stock and Surface builds of the [combined FFmpeg tools](../upstream/media_build.py).

```sh
python3 ports/ffmpeg/parser_combine/check.py \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/parser-combine-check
```

The check compares frame bytes and cursor state at forward and backward boundaries, including padding and EOF. It compares complete frames, timestamps and stream offsets from the public H.264, DNxHD and MPEG-2 parsers as input is split from one byte per call up to a whole stream. MPEG-2 also exercises timestamp lookup during picture reordering. On Linux, the direct check injects allocator refusals into prefix growth and frame completion. [Timestamp lookup](../parser_clock/clock.vive) · [Public and direct probe](check.c)
