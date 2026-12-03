# Microsoft Media Server URLs

MMS over HTTP (`mmsh:`) and TCP (`mmst:`) share one checked ASF header
parser, stream index, and media reader. Surface owns request negotiation,
stream selection, fragmentation, padding, keepalives, and time-seek rollback.
The adapters supply FFmpeg's URL, allocation, and logging APIs.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-mms` in the candidate for [`libavformat/mms.c`](ffmpeg.patch).

Run `python3 ports/ffmpeg/avformat/protocols/mms/check.py "$OUT"` with both
registered protocols in the stock and checked builds. The local HTTP and binary
MMS peers capture the actual requests. They stream a freshly muxed ASF file
through FFmpeg and FFprobe and exercise failure paths with malformed replies.

At TCP end-of-stream, stock returns zero bytes to FFmpeg's retrying URL
wrapper. The checked reader returns `AVERROR_EOF` so finite streams finish.
It also reports a header with no usable streams as an error and reserves enough
space for a 254-byte path encoded as UTF-16. The test checks those cases
separately and compares the two native consumers on the same continuing stream.
