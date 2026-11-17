# Streaming JPEG parser

`stream.vive` finds JPEG picture boundaries across packet chunks. It carries the four-byte marker window, a partially skipped application segment and whether a picture has started. A prefix split across chunks can return a negative boundary to FFmpeg's shared frame-buffer combiner. Complete-frame callers receive their original byte view.

Configure with `--enable-libvive-mjpeg-parser`. The same parser handles the public MJPEG and JPEG-LS codec IDs. `python3 check.py --stock BUILD/stock --link BUILD/link --work /tmp/jpeg-parser` compares the rolling state, retained and direct buffers, signed boundaries and EOF flushing against the pinned parser. [Original FFmpeg parser](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mjpeg_parser.c) · [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1)
