# HLS manifest reader

The checked body of FFmpeg 8.1.1 `parse_playlist` reads master and media
playlists. It parses quoted and escaped attributes, variant and rendition
tags, encryption method and IV selection, initialization maps, durations,
sequence numbers, byte ranges, start offsets and end markers. It creates
segment records and advances the first timestamp when a refreshed playlist
drops early segments. FFmpeg still owns transport setup and closure, nested
media demuxing, native object allocation, URL validation, rendition creation
and hexadecimal key conversion.

Use the [paired build](../../../libraries.md#choose-the-build) with `--enable-libvive-hls-manifest` in the candidate. The [worker](manifest.vive) runs through [`hls.c`](ffmpeg.patch). See the [C probe](client.c) and the [recorded comparison](../qualification.json) for the inputs behind the result below.

On M5 Max and Xeon Platinum 8573C the registered demuxer matched stock on
local and loopback HTTP input. Media fixtures covered MPEG-TS, single-file
fragmented MP4, implicit byte ranges, AES-128, master/rendition metadata,
masked sequence numbers and negative durations. The public client compared
packet payload CRCs, timestamps, metadata and seek results. Original ffprobe
packet listings and ffmpeg stream-copy framecrc output matched for seven
valid playlists on both transports. Six malformed local playlists returned
the same open errors.
