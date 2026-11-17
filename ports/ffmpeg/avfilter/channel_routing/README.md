# Audio channel routing

These providers plug into FFmpeg 8.1.1's registered audio filters.

| Filter | Surface implementation |
| --- | --- |
| `channelmap` | Parses named and numbered routes, checks the output permutation, resolves input channels against the negotiated layout and reassigns planes in place. [Map](map.vive) |
| `channelsplit` | Creates output pads, negotiates each channel's format and shares the original plane with each live output. Its scheduler forwards input demand, timestamps and terminal status. [Split](split.vive) |
| `join` | Resolves explicit maps, then assigns unused channels by name and position. The joined frame retains one reference for each distinct backing buffer. [Join](join.vive) |
| `amerge` | Selects the output layout and sample permutation, consumes the same number of samples from each input, and interleaves packed audio. The shortest input determines the final output sample. [Merge](merge.vive) |

The adapters use FFmpeg to resolve channel names and layouts, allocate and
reference AVFrames, read and write plane pointers, negotiate pads and deliver
frames or status. Map, split and join share existing sample storage. The packed
merge copies samples into its output frame.

From the repository root, build the stock and Surface versions with the same
pinned FFmpeg archive, then run the public CLI and frame-ownership checks.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.channel_routing.build stock --out /tmp/routing --archive ffmpeg.tar.gz
python3 -m avfilter.channel_routing.build vive --out /tmp/routing --archive ffmpeg.tar.gz
python3 -m avfilter.channel_routing.check /tmp/routing/stock/ffmpeg /tmp/routing/vive/ffmpeg
```

The checks compare PCM samples, per-frame checksums and timestamps, and refusal
codes. They also inspect storage through libavfilter's public API. One case
intentionally differs from stock 8.1.1. When a repeated input buffer precedes
a distinct buffer, upstream `join` can drop the only reference to the latter.
The frame ownership check detects that condition before reading the affected
plane. The Surface filter keeps both buffers alive. [Reproducer](join_buffers.c)
