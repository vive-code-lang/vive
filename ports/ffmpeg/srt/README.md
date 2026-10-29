# SubRip output

The FFmpeg media build registers the checked SubRip muxer with `--enable-libvive-srt`. The package supplies two roots to `libavformat/srtenc.o`, which FFmpeg calls when it opens the muxer and writes subtitle packets. The input packet and its optional subtitle-position side data are borrowed for the duration of the call.

The original `fate-sub-subripenc` and `fate-sub-textenc` targets exercise the registered writer. The clients in `tests/` also use FFmpeg's public AVFormat API to check packet timestamps, coordinates, writes and failures.
