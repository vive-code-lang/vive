# Video4Linux capture buffers

Surface requests and maps single-plane or single-plane-in-multiplanar capture
buffers, starts the stream, validates dequeued frames, and chooses whether to
lend a mapped buffer or copy a frame to keep the driver supplied. Packets
retain their pool. Closing the device detaches the driver under the same lock
used by packet release. The mappings stay live until the last borrowed packet
is freed. A failed setup releases the maps it constructed.

`check.py --stock STOCK --vive CHECKED` runs the registered FFInputFormat
with an in-memory ioctl and mmap backend. It compares timestamps, pixels,
queue pressure, interrupted/nonblocking reads, corrupt frames and both Linux
buffer layouts. The checked cases retain a frame through close and fail seven
distinct steps during setup.
