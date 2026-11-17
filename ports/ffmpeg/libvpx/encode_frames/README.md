# libvpx encoder frames

The registered VP8 and VP9 encoders feed libvpx through the same checked frame path. FFmpeg retains its public codec registrations. The linked libvpx SDK produces the compressed bytes.

- [frame.vive](frame.vive) submits frames, applies temporal-layer and per-frame controls, pairs delayed alpha output and finishes two-pass statistics.
- [queue.vive](queue.vive) drains SDK packets, retains delayed output and associates error statistics with the right packet.
- [metadata.vive](metadata.vive) carries durations, opaque references and HDR10+ data across dropped and delayed frames.
- [roi.vive](roi.vive) quantizes rational quality offsets and paints overlapping regions in priority order. [bytes.vive](bytes.vive) writes the alpha block and handles pixel and packet buffers.

Build FFmpeg 8.1.1 with `--enable-libvpx`. For the checked build, also apply `ffmpeg.patch`, install the archive with `build.library`, and pass `--enable-libvive-libvpx-encode-frames`. Run `python3 check.py --stock STOCK_BUILD --vive CHECKED_BUILD` against those build directories. The check compares packet bytes and metadata through FFmpeg's public encode API and exercises overlapping and malformed region maps.
