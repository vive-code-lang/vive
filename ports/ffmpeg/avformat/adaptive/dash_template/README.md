# DASH segment-name templates

The checked implementation replaces both procedures in FFmpeg 8.1.1
`libavformat/dash.c`. It recognizes the four standard substitutions, escaped
dollars and single-digit padding, and writes signed decimal values into the
caller's bounded buffer. FFmpeg emits the malformed-format diagnostic.

Use the [paired build](../../../libraries.md#choose-the-build) with `--enable-libvive-dash-template` in the candidate. The [worker](template.vive) runs through [`dash.c`](ffmpeg.patch). See the [C probe](client.c) and the [recorded comparison](../qualification.json) for the inputs behind the result below.

The original DASH muxer produced byte-identical MPDs, initialization segments
and four media segments from the FATE `audio-reference/yo.raw-short.wav` fixture
on Apple M5 Max and Intel Xeon Platinum 8573C. The writer client also matched
stock on 9,600 whole-buffer comparisons per host. Its cases exercise signed
extrema, invalid identifiers, truncation and untouched tails. This result
covers the shared naming routine. Manifest parsing, segment scheduling and
media muxing use their respective FFmpeg components.
