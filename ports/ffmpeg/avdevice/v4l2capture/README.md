# Video4Linux capture buffers

Surface requests and maps single-plane or single-plane-in-multiplanar capture
buffers, starts the stream, validates dequeued frames, and chooses whether to
lend a mapped buffer or copy a frame to keep the driver supplied. Packets
retain their pool. Closing the device detaches the driver under the same lock
used by packet release. The mappings stay live until the last borrowed packet
is freed. A failed setup releases the maps it constructed.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for V4L2 input on Linux. The checked build uses `--enable-libvive-v4l2-capture`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/v4l2capture/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) runs the registered FFInputFormat
with an in-memory ioctl and mmap backend. It compares timestamps, pixels,
queue pressure, interrupted/nonblocking reads, corrupt frames and both Linux
buffer layouts. The checked cases retain a frame through close and fail seven
distinct steps during setup.
