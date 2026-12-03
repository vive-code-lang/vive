# SFTP URLs

The Surface procedures choose SSH options and authentication methods, open and
close files and directories, implement seeking, and translate SFTP entries
into FFmpeg metadata. The adapter calls libssh. An explicit URL port and
timeout take precedence over SSH configuration defaults. File size advances
after a successful write.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-sftp` in the candidate for [`libavformat/libssh.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/sftp/check.py "$OUT"` with
AsyncSSH installed and stock/checked FFmpeg builds using libssh. The fixture
starts an SSH2 server restricted to a temporary directory, creates temporary
keys, and exercises password, key and fallback authentication, regular files,
directory entries, seek, rename, deletion and complete FFmpeg transfers in
both directions. To compare stock on hosts whose global SSH configuration
overrides explicit URL ports, use a private test configuration.
