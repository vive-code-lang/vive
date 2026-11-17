# Registered FFprobe

Build this port to use the upstream FFprobe command and its complete option table. Libavformat opens the configured containers and protocols. Libavcodec decodes selected streams, including subtitles. Surface controls which sections appear, which packets and frames to read, how time intervals end, and how decoded records reach the formatter.

With a pinned FFmpeg 8.1.1 build that retains its source, objects, libraries, `ffmpeg`, and `ffprobe`, run the following commands from the Vive repository root.

```sh
python3 ports/ffmpeg/probe/registered/build.py --stock-build "$STOCK" --out "$WORK/registered-probe"
"$WORK/registered-probe/ffprobe" -v error -show_frames -show_packets -of json input.mp4
python3 ports/ffmpeg/probe/registered/check.py --app "$WORK/registered-probe/ffprobe" \
  --stock-build "$STOCK" --work "$WORK/probe-cases" --report "$WORK/probe-results.json"
```

The relink uses the original FFmpeg Makefile's compiler and linker options. The combined source build enables this port with `--enable-libvive-ffprobe`. No stock FFprobe process runs on the execution path. [Provider registration](../../upstream/packages/ffprobe.py) · [Pinned FFmpeg build](../../upstream/README.md)

The section graph comes from the upstream command. A named projection uses the complete FFmpeg quoting and escaping grammar, including sections that share a display name. Surface resolves whether each section has a selected descendant once for the report. The stream specifier matches against the live AVFormatContext. The packet loop uses native decoder send/receive, separates subtitle lifetime from AVFrame lifetime, and drains delayed frames.

The differential creates reordered MPEG-4/AAC MP4, captioned Matroska, MPEG-TS programs, FLAC, Ogg, PNG and SRT. It compares selected records and whole reports on files and actual pipes, exercises each media-report writer, checks invalid inputs and selectors, and compares the configured command's format and codec inventories. Run `graph_check.py --checked "$CHECKED" --stock "$STOCK" --work "$WORK/graphs" --media "$WORK/probe-cases/audio.flac"` to compare nested Mermaid and MermaidHTML diagrams emitted by the FFmpeg command and to exercise FFprobe without a caller-supplied graph configuration. The set of available formats and decoders follows the linked build.
