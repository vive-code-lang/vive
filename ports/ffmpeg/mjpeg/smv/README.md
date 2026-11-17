# SMV JPEG

SMV stores successive display frames in one tall JPEG. The registered decoder reads a new packet only when it needs another stack. Surface divides the packet duration, references the parent frame and returns each crop with its timestamp. The last crop releases the decoder's reference. Applications can keep earlier frames.

Configure FFmpeg with `--enable-libvive-mjpeg-smv`, the SMV JPEG decoder and the WAV demuxer. Run `fate-smvjpeg` with FFmpeg's `smv/clock.smv` sample. `python3 check.py --stock BUILD/stock --vive BUILD/vive --work /tmp/smv-frames` compares the registered codecs on odd crop heights, unknown PTS, packet errors, flushing and retained frame references.

The state transitions follow FFmpeg 8.1.1's `libavcodec/mjpegdec.c`. [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mjpegdec.c) · [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1)
