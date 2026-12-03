# Video4Linux output and format negotiation

Surface searches FFmpeg's ordered Linux fourcc table in both directions. The
registered output device negotiates a single raw/compressed video stream,
preserves unrelated fields in the returned format, and submits each packet as
one complete V4L2 frame. A short write reports an I/O error and a failed setup
releases its descriptor.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for V4L2 input and output on Linux. The checked build uses `--enable-libvive-v4l2-device`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/v4l2/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) compares the enabled fourcc mappings,
RGB24 and MJPEG submission, nonblocking I/O and negotiation failures. It wraps
open, ioctl, write and close with an in-memory output queue.
