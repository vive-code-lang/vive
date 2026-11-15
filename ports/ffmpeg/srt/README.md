# SubRip output

The FFmpeg media build registers the checked SubRip muxer with `--enable-libvive-srt`. The package supplies two roots to `libavformat/srtenc.o`, which FFmpeg calls when it opens the muxer and writes subtitle packets. The input packet and its optional subtitle-position side data are borrowed for the duration of the call.

The original `fate-sub-subripenc` and `fate-sub-textenc` targets exercise the registered writer. The clients in `tests/` also use FFmpeg's public AVFormat API to check packet timestamps, coordinates, writes and failures.

Run `python ports/ffmpeg/srt/tests/reentry.py /path/to/ffmpeg-build` against a corrected native or selected build. The same registered operator checks a nested `av_write_frame` from AVIO, a nested write from the missing-timestamp log, and an end time that crosses the signed 64-bit limit. Its first transcript retains `OUTER` among 174 bytes and emits ordinal 3 for the following cue. Each reference is the full output of both repaired native and checked builds from the two original FFmpeg 8.1.1 distributions.

The reentry fixture accepts the FFmpeg build directory as its sole positional argument. It compiles its client against that build’s libraries, so use the same configured build whose muxer behavior you intend to inspect.
