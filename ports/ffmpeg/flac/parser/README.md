# FLAC stream parser

FFmpeg can hand its FLAC parser a whole frame, a partial packet, or several frames together. The Surface parser scans candidate headers, scores adjacent frame boundaries, delays emission until enough evidence is available, and flushes remaining packets at EOF. Its channel layout and timestamps feed the original `av_parser_parse2` API. The C adapter supplies resizable storage and binds returned spans to FFmpeg’s input or parser buffer. [Parser](parser.vive) · [Marker scoring](score.vive) · [Host binding](flac_parser_adapter.h)

Pass a pinned FFmpeg 8.1.1 codeload archive to both build commands. The stock and enabled builds expose the same FLAC parser registration.

```sh
python3 ports/ffmpeg/flac/parser/build.py stock --out "$BUILD" --archive "$FFMPEG_ARCHIVE" --core core
python3 ports/ffmpeg/flac/parser/build.py vive --out "$BUILD" --archive "$FFMPEG_ARCHIVE" --core core
python3 ports/ffmpeg/flac/parser/check.py --stock "$BUILD/stock" --candidate "$BUILD/vive" \
  --samples "$FATE_SAMPLES" --out "$BUILD/checks"
```

The public client compares consumed bytes, packet contents, duration, timestamps, channel layout and diagnostics on each call. It covers complete frames, fragmented and joined inputs, seeks, reopening, EOF, and caller-provided layouts. The final run compared 45,600 calls and 1,136 emitted packets across 37 cases on each of M5 Max and Xeon. The M5 run used the configured build. The Xeon run linked the registered parser object and native Surface worker into the pinned stock build. [Differential runner](check.py) · [Public client](client.c)
