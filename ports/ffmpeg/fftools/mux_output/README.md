# FFmpeg output muxing

The registered FFmpeg command calls these Surface procedures when it starts
an output stream, writes a packet and finishes an output file.

- [packet.vive](packet.vive) applies the file size limit before touching a
  packet's clocks or counters. For copied audio, the running sample clock
  preserves timestamps when the input time base is coarse.
- [lifecycle.vive](lifecycle.vive) initializes codec parameters and bitstream
  filters, publishes SDP, writes headers and trailers, checks empty streams
  and releases partially initialized outputs.
- [report.vive](report.vive) selects latency intervals and accumulates packet,
  frame, byte and header counts. Native adapters format the selected fields
  through FFmpeg's log callbacks.

The [mux worker](../mux/packets.vive) drains bitstream filters and queues.
[Timestamp ordering](../mux_timestamps/timestamps.vive) repairs DTS after
rescaling. These three packages can be linked into the same command.

Use the configured FFmpeg 8.1.1 stock build with its default codecs enabled.
The private fixtures link twice against the original and transformed muxer
translation units to compare ownership, error results and log output.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/mux_output"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" \
  ffmpeg_mux ffmpeg_mux_output ffmpeg_mux_timestamps
python3 ports/ffmpeg/fftools/mux_output/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/mux_output/check_native.py "$STOCK" "$CHECKED"
python3 ports/ffmpeg/fftools/mux_output/check_lifecycle.py "$STOCK" "$CHECKED"
```
