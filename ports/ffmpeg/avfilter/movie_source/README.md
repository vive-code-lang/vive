# Movie and audio file sources

`movie` opens the best video stream by default. `amovie` opens the best audio
stream. Both accept FFmpeg stream specifiers and expose one output pad per
selected stream. For example, this graph reads video and audio from the same
file and records each output's frame checksums.

```sh
ffmpeg -filter_complex 'movie=clip.mkv:s=v+a[v][a]' -map '[v]' -map '[a]' -f framecrc -
```

[input.vive](input.vive) opens the container, selects streams, opens their
decoders and owns setup and teardown. [buffers.vive](buffers.vive) negotiates
the decoder's buffers and the video or audio properties of each output.
[pump.vive](pump.vive) receives pending pictures before submitting another
packet, drains each decoder at EOF and tracks timestamps across discontinuities
and loops. [commands.vive](commands.vive) parses seek requests and writes
duration responses, including the prefix that fits in a short buffer.

FFmpeg supplies its registered filters, file and codec interfaces, frame
allocation and graph scheduler. Run the same registered graphs against stock
and the checked sources from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
for mode in stock vive; do
  python3 -m avfilter.movie_source.build "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 -m avfilter.movie_source.check "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg"
```

The comparison creates its inputs in a temporary directory. It checks exact
PCM and picture output, frame checksums, discontinuous timestamps, decoder
draining with B-pictures and rejected inputs. It also links a client against
each build to seek, read the duration, and drain the graph after those calls.
