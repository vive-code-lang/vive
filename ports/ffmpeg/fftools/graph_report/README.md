# FFmpeg execution graph reports

The FFmpeg command calls Surface from its filter workers and once more during
cleanup. Each worker formats its configured graph while the filter links are
alive. At cleanup the command assembles those fragments, describes the live
input and output streams, and publishes the complete report.

| Source | Responsibility |
| --- | --- |
| [document.vive](document.vive) | Opens the formatter, preserves its nesting around worker fragments, assembles complex and simple graphs, and releases the writer on success or failure. |
| [topology.vive](topology.vive) | Walks graph endpoints, filters and pads. Label dictionaries link the displayed filter graph to input and output streams. |
| [streams.vive](streams.vive) | Describes files, codecs, decoders, encoders, and the links for stream copy and transcoding. |
| [media.vive](media.vive) | Selects link fields and units for audio, video, subtitles, and hardware frame descriptions. |
| [identifier.vive](identifier.vive) | Produces the graph prefixes and sanitized identifiers shared by sections and edges. |

The native adapters borrow FFmpeg objects and pass the selected values to
its text formatter. The [shared writer implementation](../../probe/registered/)
serves both ffmpeg and ffprobe.

Run the comparison against a configured FFmpeg 8.1.1 build with its default
formats and filters. The qualification command links copies of the changed
objects with the stock build's remaining libraries.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/graph_report"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_graph_report ffprobe
python3 ports/ffmpeg/fftools/graph_report/check.py "$STOCK" "$CHECKED"
```

The suite compares six command graphs byte-for-byte in all nine formats.
Native fixtures cover partial construction, writer errors, reconfiguration,
hardware-frame buffer references, and stream names with no codec descriptor.
The hardware fixture uses FFmpeg objects in memory.
