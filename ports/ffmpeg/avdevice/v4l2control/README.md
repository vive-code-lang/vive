# Video4Linux capture setup and source enumeration

Surface selects the single- or multiplanar queue from the device's own
capability mask, chooses an input, negotiates pixel formats, configures the
stream, and builds a source list. The device's file operations and ioctl
records are native bindings. The V4L2 kernel interface metadata stays in
FFmpeg's platform-conditional format table.

`check.py --stock STOCK --vive CHECKED` compares source probing and listing
against a generated device directory. It also checks a node with different
device and aggregate capabilities. Run the adjacent v4l2capture suite against
the same build to exercise stream setup and negotiation through packet read.
