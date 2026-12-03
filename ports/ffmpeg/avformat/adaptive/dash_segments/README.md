# DASH segment-list output

The registered DASH muxer writes MPD SegmentTemplate, SegmentTimeline,
SegmentList and BaseURL elements through checked Surface. It computes sliding
window starts, combines contiguous identical-duration timeline rows, emits
byte and index ranges, and formats ISO-8601 duration text. AVIO writes, scalar
formatting and the HLS playlist call use FFmpeg's host interfaces.

Use the [paired build](../../../libraries.md#choose-the-build) with `--enable-libvive-dash-segments` in the candidate. The [worker](segments.vive) runs through [`dashenc.c`](ffmpeg.patch). See the [C probe](client.c) and the [recorded comparison](../qualification.json) for the inputs behind the result below.

On Apple M5 Max and Xeon Platinum 8573C, 128 combinations of muxer state
matched 39,195 bytes of stock XML and duration output. Five registered CLI
profiles produced the same 27 manifests and media files as stock. They covered
both template forms, separate segments, a single file, and a two-segment
window.
