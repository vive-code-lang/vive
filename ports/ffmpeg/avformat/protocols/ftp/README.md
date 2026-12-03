# FTP

The registered FTP protocol runs its session, control and data connections in Surface. The session negotiates authentication, features and passive ports, tracks transfer and restart positions, and reconnects interrupted downloads. The directory reader interprets MLSD facts or falls back to NLST. The native adapter supplies FFmpeg socket, URL, allocation, logging and calendar APIs.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-ftp` in the candidate for [`libavformat/ftp.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/ftp/check.py "$OUT"` runs a local passive FTP server and compares stock and checked clients. The receiver records every control command and upload. The cases cover EPSV and PASV, credentials, interrupted transfers and control connections, buffered and restarted reads, directory metadata and overlong records, path mutations, and full FFmpeg download and upload commands.
