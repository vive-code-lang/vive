# Input stream descriptors and resources

Seventeen checked Surface procedures connect to FFmpeg 8.1.1
`fftools/ffmpeg_demux.c`. They configure input streams and stream groups,
choose decoders, apply display orientation and channel layouts, select unused
streams, validate attachment names, and release input resources.

`groups.vive` builds the internal xstack graph from tile indexes and positions,
sets crop offsets and transfers side data to the output filter.
`attachments.vive` preserves explicit output filenames and checks names supplied
by attachment metadata. Its DOS device rules use `HAVE_DOS_PATHS`.
`lifetime.vive` accumulates per-stream and per-file statistics and orders
decoder, bitstream filter, stream, group and file release.

AVFormat and AVCodec objects, option matching, I/O, hardware queries, matrix
primitives and refcounting remain native. When appending to an existing
`side_data_prefer_packet` option, the adapter terminates the comma prefix.
The pinned C writes only the comma into an uninitialized local buffer.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/demux_setup"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_demux_setup
python3 ports/ffmpeg/fftools/demux_setup/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg" --full
python3 ports/ffmpeg/fftools/demux_setup/check_native.py "$STOCK" "$CHECKED"
```

Add `--samples PATH` to `check.py` to include the HEIF fixtures from a FATE sample root containing `heif/` and `heif-conformance/`.
