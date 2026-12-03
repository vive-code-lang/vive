# Registered FFprobe

Build this port to use the upstream FFprobe command and its complete option table. Libavformat opens the configured containers and protocols. Libavcodec decodes selected streams, including subtitles. Surface controls which sections appear, which packets and frames to read, how time intervals end, and how decoded records reach the formatter.

## Relink FFprobe and compare a report

Follow the [stock command setup](../../fftools/README.md#prepare-command-tests) to build FFmpeg 8.1.1 and set `STOCK` and `WORK`. The comparison generates media under `$WORK/probe-cases` and checks the registered program against stock. Inspect the generated FLAC file with the same executable.

```sh
python3 ports/ffmpeg/probe/registered/build.py --stock-build "$STOCK" --out "$WORK/registered-probe"
python3 ports/ffmpeg/probe/registered/check.py --app "$WORK/registered-probe/ffprobe" \
  --stock-build "$STOCK" --work "$WORK/probe-cases" --report "$WORK/probe-results.json"
"$WORK/registered-probe/ffprobe" -v error -show_frames -show_packets -of json "$WORK/probe-cases/audio.flac"
```

The relink uses the original FFmpeg Makefile's compiler and linker options. The combined source build enables this port with `--enable-libvive-ffprobe`. No stock FFprobe process runs on the execution path. [Provider registration](../../upstream/packages/ffprobe.py) · [Pinned FFmpeg build](../../upstream/README.md)

The section graph comes from the upstream command. A named projection uses the complete FFmpeg quoting and escaping grammar, including sections that share a display name. Surface resolves whether each section has a selected descendant once for the report. The stream specifier matches against the live AVFormatContext. The packet loop uses native decoder send/receive, separates subtitle lifetime from AVFrame lifetime, and drains delayed frames.

The differential creates reordered MPEG-4/AAC MP4, captioned Matroska, MPEG-TS programs, FLAC, Ogg, PNG and SRT. It compares selected records and whole reports on files and actual pipes, exercises each media-report writer, checks invalid inputs and selectors, and compares the configured command's format and codec inventories. With both programs from the [paired build](../../upstream/media.md#build-and-compare), run `python3 ports/ffmpeg/probe/registered/graph_check.py --checked "$PWD/.research-cache/ffmpeg/vive-media-builtin/vive" --stock "$STOCK" --work "$WORK/graphs" --media "$WORK/probe-cases/audio.flac"` to compare nested Mermaid and MermaidHTML diagrams emitted by the FFmpeg command and to exercise FFprobe without a caller-supplied graph configuration. The set of available formats and decoders follows the linked build.

## Performance

Run `python3 ports/ffmpeg/probe/registered/benchmark.py --stock "$STOCK" --checked "$WORK/registered-probe" --work "$WORK/timing" --report "$WORK/timing.json"`. Both paths are directories containing the respective executables. Pass `--baseline` to include an earlier Vive build. The runner checks output bytes first, then interleaves whole-process measurements and sends stdout to the null device. The NUT fixture has 12,000 small raw-video packets so packet and frame reporting dominate its I/O. The pixel-format inventory exercises many short nested records.

The built-in writers accept counted byte spans. JSON and XML also assemble short fields in their existing scratch buffer and stream longer values. On an M5 Max, 13 interleaved runs of the configured commands gave these median times in milliseconds. The baseline is the functional Surface port before these two changes.

| Command | Stock FFprobe | Surface baseline | Surface optimized |
| --- | ---: | ---: | ---: |
| Packet JSON | 85.1 | 91.8 | 60.3 |
| Packet compact | 59.7 | 58.9 | 47.8 |
| Packet XML | 47.8 | 72.2 | 48.2 |
| Decoded-frame JSON | 89.7 | 75.4 | 78.4 |
| Pixel-format JSON | 16.0 | 14.7 | 16.2 |

The packet workloads improved over the Surface baseline in every interleaved cohort. Decoded-frame JSON beat stock in the configured run and took about 4% longer than the Surface baseline. The pixel-format inventory was within 2% of stock and about 10% slower than the baseline in this run. Absolute timings varied with machine activity. A separate implementation scanned input strings for borrowable spans; it brought no consistent gain on the packet workloads or a held-out 272 KB metadata title.

Compilation is measured separately. Launching the native exporter once per module and lowering all 22 Surface modules (66 exported procedures) took a median of 2.03 seconds over five runs on the same host. That clock ends before Clang compiles and links the generated sources.
