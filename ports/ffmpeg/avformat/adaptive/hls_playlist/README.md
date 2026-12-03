# HLS playlist writer

The eight FFmpeg 8.1.1 helpers in `libavformat/hlsplaylist.c` use checked
Surface to write master and media playlists. Surface selects and orders the
rendition attributes, version, cache policy, target duration, sequence,
playlist type, discontinuities, byte ranges, map, program date, URL and end
marker. The host writes bytes to AVIO, formats scalar values, and calls the
platform calendar functions. The original HLS and DASH muxers share these
helpers.

Use the [paired build](../../../libraries.md#choose-the-build) with `--enable-libvive-hls-playlist` in the candidate. The [worker](writer.vive) runs through [`hlsplaylist.c`](ffmpeg.patch). See the [C probe](client.c) and the [recorded comparison](../qualification.json) for the inputs behind the result below.

On Apple M5 Max and Intel Xeon Platinum 8573C, 768 calls combining optional
fields, four rounding modes and three time zones matched stock output and
returned clock values. The registered HLS muxer wrote matching master
playlists and media playlists for MPEG-TS and single-file fragmented MP4. All
media bytes and packet listings from the FATE audio fixture matched.
