# Audio resampling filter

FFmpeg inserts `aresample` when audio links need different formats, layouts
or sample rates. The same filter can be selected explicitly to configure
dithering, timestamp compensation, rematrixing and other libswresample
options.

[config.vive](config.vive) negotiates input and output capabilities, selects
the downmix parameters from link side data and computes the output/input
sample-rate ratio. [frame.vive](frame.vive) owns consumed and allocated
frames. It accounts for buffered samples, converts timestamps using the
resampler's clock, removes channel-dependent metadata after a layout change,
and drains the remaining audio at end of stream.

The [adapter](adapter.h) hands these workers FFmpeg frame and format
references and calls the public SWR API. Enabling `--enable-libvive-swr`
also selects the checked [resampling engine](../../swresample/README.md).

## Compare the registered filter

From the repository root, [prepare the pinned archive and compiler](../../upstream/README.md#prepare-the-source-and-compiler). Keep `ARCHIVE` set in this shell. This pair isolates the filter callback and uses FFmpeg's native resampler in both builds.

```sh
OUT=$(mktemp -d)
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.aresample.build stock --out "$OUT" --archive "$ARCHIVE"
python3 -m avfilter.aresample.build vive --out "$OUT" --archive "$ARCHIVE"
python3 -m avfilter.aresample.check "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
python3 -m avfilter.aresample.check_api "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
```

The first check compares PCM bytes, frame checksums and rejected graph configurations. The second links a [public API client](live.c) against each build and compares frame metadata, PCM, EOF and allocation outcomes. Each prints the number of matching observations. With `OUT` still set you can [convert one second of audio](../README.md#try-an-audio-graph).
