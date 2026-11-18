# Segment muxer

FFmpeg's segment and stream_segment muxers use checked Surface to select
the reference stream, parse forced time and frame boundaries, decide when
each packet starts a segment, update timestamps and counters, and write list
entries. Output supports flat, CSV, M3U8, EXT and ffconcat lists. FFmpeg
opens and closes each child muxer, transfers stream extradata, rescales
timestamps and writes packets through its normal chained muxer.

The original M5 Max and Xeon Platinum 8573C commands produced identical files
with duration, explicit time, explicit frame, empty segment, reset timestamp
and list-format options. A libavformat client remuxed MPEG-2 video with B
frames and MP2 audio, matching the full segment files and CSV. The helper
client compared 18 pairs of valid and invalid time/frame options and 25
list entries with commas, quotes, newlines and carriage returns.
