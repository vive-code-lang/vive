# SeekHead and deferred cues

The registered demuxer follows SeekHead references on a seekable source.
A referenced element can add new rows while it is read, so the walker
refreshes the list count and address on each iteration. It saves the current
EBML ID and restores the previous parser position after each attempted read.
Cues stay deferred until a seek asks for them. [SeekHead walker](index.vive)

Cue timestamps and segment-relative positions become native AVStream index
entries. Each coordinate resolves its own track, so a missing or disabled
track does not discard the other positions in that cue.

Follow the [registered reader setup](../README.md#registered-reader) to build the stock and checked profiles with Matroska and the `mkvseek` and
`mkv-seekhead` options. The [public seek suite](../seek/README.md) checks packet
results through FFprobe and libavformat. The [muxed-file suite](../seek/mux_check.py)
also covers multiple SeekHeads, split buffers and newly grown indexes.
