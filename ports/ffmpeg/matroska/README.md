# Checked Matroska packet probe

The standalone probe demuxes MPEG-4 Part 2 ASP and little-endian signed 16-bit PCM from a complete Matroska input. It accepts a file or stdin. The checked Vive source reads the EBML header, Segment Info, track entries and media blocks. The C client reads bytes and prints a report after the whole input succeeds. The ordinary macOS executable links only the system C library. [EBML code](ebml.vive) · [Track and header parsing](header.vive) · [Packet iteration](packet.vive) · [EBML specification](https://www.rfc-editor.org/rfc/rfc8794.html) · [Matroska specification](https://www.rfc-editor.org/rfc/rfc9559.html)

The four exports borrow the same immutable byte span. They return false on malformed input or a refused profile. Results are published only on success. The caller retains that span for the lifetime of every returned offset. [Native signatures](matroska.h)

1. Call `vive_mkv_open` once for the segment boundary, track table, first cluster, timestamp scale in nanoseconds and optional Segment Duration. A missing duration has width zero. Otherwise the value contains the original 32- or 64-bit IEEE bits in Segment ticks.
2. Call `vive_mkv_select` for the first video and audio track numbers in file order. `vive_mkv_track` enumerates track dimensions or PCM rate and channels, codec-private spans and default duration in nanoseconds. End of table returns track zero.
3. Start `vive_mkv_packet` at the returned media offset with cluster end and time both zero. Pass its returned cursor, bound and time to the next call. A nonzero track identifies a borrowed packet span, block position, stored presentation timestamp in ticks, container key flag and optional explicit BlockDuration in ticks. An absent BlockDuration is UINT64_MAX. A negative absolute block time yields the pinned demuxer’s no-timestamp sentinel, INT64_MIN. Track zero means end of input.

This milestone handles one finite or EOF-sized Segment, finite or unknown-size Clusters, un-laced SimpleBlocks and BlockGroups. The probe requires Info and Tracks before the first Cluster, both selected codecs, at most 64 supported tracks, a positive integer PCM sample rate, and one or two PCM channels. It recognizes multiple references and explicit block durations. Decoder reordering, inferred DTS and packet durations, EBML CRC verification, seeking, lacing, encryption/compression, subtitle and other codec tracks, and selected packet side data remain outside this milestone. The file and stdin entry points both read through EOF before reporting.

## Replay

```sh
python3 ports/ffmpeg/matroska/build.py --native-c "$NATIVEC" --runtime "$CORE/runtime" --out "$WORK/native"
"$WORK/native/mkv-probe" input.mkv
python3 ports/ffmpeg/matroska/check.py --app "$WORK/native/mkv-probe" \
  --stock-build "$FFMPEG_STOCK" --work "$WORK/fixtures" --report "$WORK/ordinary.json"
```

Add `--sanitize` to the build command to instrument the standalone probe and checked native exports. The recorded run used the ordinary Core emitter at `fc5d5d53` and FFmpeg 8.1.1 at `239f2c73`. Six real files and two assembled block-order cases matched 87 selected packets and 220,319 payload bytes on both ordinary and ASan/UBSan builds. The six real files also matched 525,312 decoded YUV bytes and 196,976 PCM bytes. The test fed extracted MPEG-4 private data and access units directly to the stock elementary video decoder, then compared its display-order output with stock whole-file decoding. Each of 26 refused fixtures left the failing export's results unchanged and the probe's stdout empty. [Test source](check.py) · [Recorded cases](results.json)

A constructed BlockGroup deliberately wraps an intra-coded picture in a group with references. The stored container flag is non-key. Stock FFprobe agrees with codec parsing disabled and identifies the picture as key when its MPEG-4 parser inspects the payload. The probe reports the container flag.
