# Audio and video clip reversal

FFmpeg's `reverse` and `areverse` retain a clip until the input reaches EOF.
[timeline.vive](timeline.vive) drains frames in reverse order while assigning
durations and timestamps from the original timeline. Audio also corrects
timestamps for unequal frame lengths. [samples.vive](samples.vive) reverses
samples inside each audio frame. Its record width is one sample for a planar
channel and one interleaved tuple for packed audio, including floating bit
patterns.

Both filters use one resizable table of frames and their original timestamps.
FFmpeg allocates the table, retains or frees the real AVFrames and handles
link demand and delivery. The Surface procedure owns the incoming frame
while growing the table and frees it if growth fails. The ownership check
also exercises the original registered pad, which leaves the refused frame
to its caller in FFmpeg 8.1.1.

Build both variants from the pinned FFmpeg archive and run the comparison.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.reverse.build stock --out /tmp/reverse --archive ffmpeg.tar.gz
python3 -m avfilter.reverse.build vive --out /tmp/reverse --archive ffmpeg.tar.gz
python3 -m avfilter.reverse.check /tmp/reverse/stock/ffmpeg /tmp/reverse/vive/ffmpeg
```

The check compares each clip with independently reversed source bytes and
compares its frame checksums and timestamps with stock FFmpeg. It covers all
twelve packed and planar audio formats, unequal frame sizes, sixteen audio
channels, irregular video timestamps and growth beyond the initial table.
The allocator test tracks every input reference through failed growth and
filter destruction.
