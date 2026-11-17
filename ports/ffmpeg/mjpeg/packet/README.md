# JPEG packet decoder

`decode.vive` drives the registered MJPEG decoder from packet entry to frame delivery. It selects marker readers, preserves their partial cursor, handles palette retries and missing EOI, pairs interlaced fields and runs progressive reconstruction or the hardware end callback before referencing a picture. After a picture is ready, FFmpeg continues to its selected frame-output provider. The standalone and registered marker readers share the same Surface byte search.

Configure with `--enable-libvive-mjpeg-packet`. To compare two configured builds, run `python3 check.py --stock BUILD/stock --vive BUILD/vive --work /tmp/jpeg-packets gray.jpg progressive.jpg lossless.jls`. This exercises the actual libavcodec entry with discarded, truncated and concatenated packets, partial marker errors and two-field delivery. A recording hardware callback exercises both success and failure.

The state transitions follow FFmpeg 8.1.1's `libavcodec/mjpegdec.c`, copyright Fabrice Bellard, Alex Beregszaszi and Michael Niedermayer. [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mjpegdec.c) · [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1)
