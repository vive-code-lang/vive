# Video4Linux capture setup and source enumeration

Surface selects the single- or multiplanar queue from the device's own
capability mask, chooses an input, negotiates pixel formats, configures the
stream, and builds a source list. The device's file operations and ioctl
records are native bindings. The V4L2 kernel interface metadata stays in
FFmpeg's platform-conditional format table.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for V4L2 input on Linux. The checked build uses `--enable-libvive-v4l2-control`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/v4l2control/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) compares source probing and listing
against a generated device directory. It also checks a node with different
device and aggregate capabilities. Run the [capture suite](../v4l2capture/README.md) against
the same build to exercise stream setup and negotiation through packet read.
