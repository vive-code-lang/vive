# JPEG frame output

`render.vive` finishes a decoded AVFrame. It widens subsampled components horizontally and then vertically, orients delivered planes, transforms Adobe CMYK/YCCK, reassembles ICC chunks, attaches stereo and EXIF metadata and applies the display crop. `pixels.vive` reads and writes FFmpeg's actual decoder storage, including negative strides and high-depth planes. The standalone decoder shares its black-component transform.

Configure the pinned FFmpeg build with `--enable-libvive-mjpeg-output`. Its private adapter binds AVFrame pointers and calls libavutil's side-data APIs. Run the differential against a stock build and the selected archive with `python3 check.py --stock BUILD/stock --link BUILD/link --work /tmp/jpeg-output-check`. It compares complete padded plane contents, pointers and strides after presentation, metadata and allocation-failure state.

The pixel rules follow FFmpeg 8.1.1's `libavcodec/mjpegdec.c`, copyright Fabrice Bellard, Alex Beregszaszi and Michael Niedermayer. [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mjpegdec.c) · [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1)
