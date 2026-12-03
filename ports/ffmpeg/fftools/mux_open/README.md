# Output file and stream setup

This package replaces the output-opening and stream-parameter decisions in
FFmpeg 8.1.1 `fftools/ffmpeg_mux_init.c`. The registered command calls 41
checked Surface procedures. The separate `ffmpeg_stream_selection` package
chooses the input streams and `ffmpeg_mux_queue_plan` configures their
synchronization queues.

- `open.vive` orders file allocation, start and stop times, format inference,
  overwrite checks, AVIO opening, metadata setup and streamcopy initialization.
- `stream.vive`, `defaults.vive`, `codec_selection.vive`, `formats.vive`,
  `video.vive` and `parameters.vive` configure output streams, encoders,
  filters, pixel and sample formats, frame rates, bitstream filters, scheduler
  connections and streamcopy parameters.
- `statistics.vive`, `keyframes.vive` and `attachments.vive` parse statistics
  templates, select forced-keyframe modes, expand chapter offsets and load
  attachments.
- `metadata.vive`, `groups.vive` and `iamf.vive` copy chapters and tags,
  apply program and disposition options, map stream groups, and configure
  IAMF audio elements and mix presentations.

The native adapters retain FFmpeg object layouts, local structs whose addresses
are passed to C, AVCodec and AVFormat queries, rational and floating-point
operations, dictionaries, buffer ownership, logging and AVIO. The real
FFmpeg scheduler and filtergraph entry points are used when building an output
stream.

Run from the repository root with a configured and built stock FFmpeg tree.
The default-featured checks use the native codecs, muxers and ffprobe from that
build.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/mux_open"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" \
  ffmpeg_mux_open ffmpeg_mux_queue_plan ffmpeg_stream_selection
python3 ports/ffmpeg/fftools/mux_open/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg" --audio
python3 ports/ffmpeg/fftools/mux_open/check_native.py "$STOCK" "$CHECKED"
python3 ports/ffmpeg/fftools/mux_open/check_metadata.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
```

The CLI check compares file and pipe bytes, diagnostics and exit status. The
native fixture uses real libav objects to check copied side-data ownership,
streamcopy fields, rational time bases and chapter-expanded keyframe times.

The metadata check opens the resulting files with ffprobe and compares tags,
chapter clipping, default and manual dispositions, MPEG-TS program metadata,
and IAMF stream-group creation and remapping.
