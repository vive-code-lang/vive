# DASH timeline and segment selection

The checked demuxer code reads `t`, `d` and `r` values from SegmentTimeline
XML attributes, walks repeats and discontinuities, and selects current,
minimum and maximum segment numbers for static and live representations.
The adapter obtains XML fields from libxml2, reads representation storage,
and calls FFmpeg's wall clock and rescaler.

Use the [paired build](../../../libraries.md#choose-the-build) with `--enable-libvive-dash-timeline` in the candidate. The [worker](timeline.vive) runs through [`dashdec.c`](ffmpeg.patch). See the [C probe](client.c) and the [recorded comparison](../qualification.json) for the inputs behind the result below.

M5 Max and Xeon Platinum 8573C each matched stock across 3,276 observations of
the original timeline and sequence routines. The inputs varied repeat counts,
clock targets, explicit starts, fragment lists, publication times and buffer
settings. Public demux API and ffprobe checks used libxml2-enabled FFmpeg
8.1.1 builds. They matched for local and loopback HTTP MPDs using timelines,
fixed-duration templates, segment lists, single files, sliding windows and
uppercase timeline attributes. Malformed MPDs returned matching errors.
The single-file case compares the first four packets because the stock client
timed out during its full read or seek sequence. The other valid cases
include full packet output and public seeks.
