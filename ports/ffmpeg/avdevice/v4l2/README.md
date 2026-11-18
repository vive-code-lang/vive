# Video4Linux output and format negotiation

Surface searches FFmpeg's ordered Linux fourcc table in both directions. The
registered output device negotiates a single raw/compressed video stream,
preserves unrelated fields in the returned format, and submits each packet as
one complete V4L2 frame. A short write reports an I/O error and a failed setup
releases its descriptor.

`check.py --stock STOCK --vive CHECKED` compares the enabled fourcc mappings,
RGB24 and MJPEG submission, nonblocking I/O and negotiation failures. It wraps
open, ioctl, write and close with an in-memory output queue.
