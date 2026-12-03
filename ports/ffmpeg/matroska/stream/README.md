# Registered Matroska streams

The Matroska and WebM demuxer uses `--enable-libvive-mkv-stream` for its file
probe, track lookup, read reset, stream resynchronization, cluster traversal,
packet delivery loop and close callback. The probe validates the EBML header
length before searching its body for a Matroska or WebM document type.
[Probe](probe.vive)

After a read error, the stream reader starts at the earliest reachable AVIO
position and scans for a top-level element. It resumes with an open-ended
segment so valid packets after damaged data can still be delivered. Closing
releases the packet queue, audio state and owned EBML fields. [Reader](read.vive)

The public test compares packet records and stream copies from seekable files
and pipes. It covers unknown-sized clusters, repeated blocks, short laces,
unknown tracks, trailing bytes and recovery after damaged clusters.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/stream/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/streams" --report "$WORK/streams.json"
```
