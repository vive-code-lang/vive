# HLS append and segment naming

The checked HLS muxer reads an existing playlist in append mode. It carries
forward media sequence numbers, discontinuities, keys, durations and program
dates, and restores segment entries in their original order. It also expands
string and numeric filename placeholders, extracts subtitle segment numbers
and resolves relative master-playlist URLs.

Use the [paired build](../../../libraries.md#choose-the-build) with `--enable-libvive-hls-append` in the candidate. The [worker](append.vive) runs through [`hlsenc.c`](ffmpeg.patch). See the [C probe](client.c) and the [recorded comparison](../qualification.json) for the inputs behind the result below.

On M5 Max and Xeon Platinum 8573C, four original HLS CLI append workloads
matched all 27 output files against stock. These included an explicitly
numbered sequence, fragmented MP4 in a single file and padded segment names.
The ABI client matched 96 filename expansions and 49 relative-path cases.
The native HLS muxer still owns media packet muxing, playlist window management
and filesystem operations.
