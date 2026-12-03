# Seeking in libavformat

FFmpeg's demuxers share an ordered timestamp index and a seek driver. Enable
`--enable-libvive-format-seek` to use the Surface implementation through the
usual `av_seek_frame`, `avformat_seek_file`, and index APIs.

| Source | Responsibility |
| --- | --- |
| [index.vive](index.vive) | Search for a timestamp or keyframe, insert or update an entry, and compact the ordered index. |
| [buffers.vive](buffers.vive) | Set stream decode clocks after a seek and size AVIO buffers from interleaved stream indexes. |
| [binary.vive](binary.vive) | Bracket a timestamp, interpolate its byte offset, and narrow the search using the demuxer's timestamp reader. |
| [control.vive](control.vive) | Dispatch byte and time seeks, scan packets for new index entries, rescale seek intervals, and flush stream state. |

The native headers adapt FFmpeg's stream and packet structures, allocators,
AVIO operations, and format callbacks. Index entries stay in FFmpeg's storage
so callers can borrow the original entry. A demuxer can supply its own seek or
timestamp-reading callback and still use the common index and flush behavior.

## Verify against FFmpeg 8.1.1

Use the [paired build paths](../../libraries.md#choose-the-build) with `format-seek` in the candidate. Set `SAMPLES` to the root of the [FATE sample tree](../../upstream/fate/README.md). From the Vive root, run

```sh
python3 ports/ffmpeg/avformat/seek/index_check.py "$STOCK" "$CHECKED" --out "$WORK/index"
python3 ports/ffmpeg/avformat/seek/control_check.py "$STOCK" "$CHECKED" --out "$WORK/control"
python3 ports/ffmpeg/avformat/seek/binary_check.py "$STOCK" "$CHECKED" --samples "$SAMPLES" --out "$WORK/binary"
python3 ports/ffmpeg/avformat/seek/media_check.py "$STOCK" "$CHECKED" --samples "$SAMPLES" --out "$WORK/media"
make -C "$STOCK" SAMPLES="$SAMPLES" fate-seek
make -C "$CHECKED" SAMPLES="$SAMPLES" fate-seek
```

The index and control probes compare flags, allocation failures, callback
order, public indexes, stream state, and interval rounding. The binary probe
records each timestamp read and AVIO seek. The media probe reads original
recordings through files and nonseekable inputs and compares the bytes and
metadata of packets returned after each seek.
