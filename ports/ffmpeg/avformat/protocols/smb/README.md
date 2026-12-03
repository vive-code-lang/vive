# SMB URLs

Surface controls the file and directory lifecycle, seek, deletion, listing
and metadata. Each URL uses its own Samba context. Closing one URL leaves
other open files usable. File size advances after writes, and deletion uses
the object's metadata to distinguish files from directories.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-smb` in the candidate for [`libavformat/libsmbclient.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/smb/check.py "$OUT"` with Impacket
installed and both FFmpeg builds configured for libsmbclient, GPL and version 3.
The fixture binds a temporary SMB2 server to localhost, mounts two file shares,
and compares complete transfers through FFmpeg as well as directory metadata,
mode, seek, rename and deletion. The concurrent-handle test closes one share
while the other is still being read.
