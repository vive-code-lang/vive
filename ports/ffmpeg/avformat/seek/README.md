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

Use two builds with the same FFmpeg configuration and compiler. Set `STOCK`
to the original build, `VIVE` to the build with the seek package enabled, and
`SAMPLES` to the FATE sample directory. From this directory run

```sh
python3 index_check.py "$STOCK" "$VIVE" --out /tmp/vive-seek/index
python3 control_check.py "$STOCK" "$VIVE" --out /tmp/vive-seek/control
python3 binary_check.py "$STOCK" "$VIVE" --samples "$SAMPLES" --out /tmp/vive-seek/binary
python3 media_check.py "$STOCK" "$VIVE" --samples "$SAMPLES" --out /tmp/vive-seek/media
make -C "$STOCK" SAMPLES="$SAMPLES" fate-seek
make -C "$VIVE" SAMPLES="$SAMPLES" fate-seek
```

The index and control probes compare flags, allocation failures, callback
order, public indexes, stream state, and interval rounding. The binary probe
records each timestamp read and AVIO seek. The media probe reads original
recordings through files and nonseekable inputs and compares the bytes and
metadata of packets returned after each seek.
