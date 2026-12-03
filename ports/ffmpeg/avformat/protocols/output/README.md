# Tee and MD5 output protocols

`tee.vive` opens each child from its quoted filename and options, selects the smallest nonzero packet size, and forwards writes or closes to every child. If several children fail, the last error reaches the caller. The tee muxer also uses the checked `ff_tee_parse_slave_options` through its original library interface.

`md5.vive` uses the public `av_md5_*` digest API. Closing the URL writes 32 lowercase hex digits and a newline to stdout or a nested URL. The digest context is released even when opening that destination fails.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-outputs` in the candidate for [`libavformat/md5proto.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/output/check.py "$OUT"` on the combined media build's `stock` and `vive` directories. The observer checks child files, packet settings, quoted separators, option errors, cleanup after a child fails to open, and nested digest output. A separate stream-copy command checks both executables against the file bytes and Python's independent MD5 implementation.
