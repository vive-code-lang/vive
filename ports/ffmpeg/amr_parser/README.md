# AMR parser

Use the AMR parser provider for registered narrowband and wideband packet splitting. Its state tracks channel position, partial frames and cumulative bitrate. The format and parser share one native frame-size table. FFmpeg’s existing `ff_combine_frame` owns the packet buffer.

One checked call updates a 56-byte state buffer. The adapter reads the packet boundary, duration and bitrate from its first three words. The remaining four words belong to the Vive parser. The fields have a fixed little-endian representation on every host.

Build stock and Vive from the same FFmpeg 8.1.1 source. Either build accepts an explicit `--native` compiler path. The Vive build also supports `--local-exports`.

```sh
python ports/ffmpeg/amr_parser/build.py stock --cc clang --archive "$archive" --out "$build"
python ports/ffmpeg/amr_parser/build.py vive --cc clang --archive "$archive" --out "$build"
python ports/ffmpeg/amr_parser/check.py --stock "$build/stock/amr-parser-client" --selected "$build/vive/amr-parser-client" --out "$results"
```

The client uses `av_parser_parse2` and records the bytes consumed and emitted on every call, plus duration, running bitrate, channel layout and frame offsets. It exercises fragmented and complete inputs, exact boundaries, truncated frames, end-of-stream flushing and layout changes between calls.
