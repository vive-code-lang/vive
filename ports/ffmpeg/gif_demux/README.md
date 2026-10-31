# GIF input format

The GIF demuxer scans the GIF87a or GIF89a header and exposes the original
compressed byte stream to FFmpeg's GIF parser. Seekable inputs also publish the
image count, accumulated graphics-control delay, comments and frame rate.
Pipes preserve the header for the first packet and do not scan the rest of the
input. The scanner holds at most one fixed-size field at a time. AVIO owns the
read buffer and FFmpeg owns the packet payload.

Build the provider with the `gif_demux` package and configure FFmpeg with
`--enable-libvive-gif-demux`. The checked entry points decide which blocks to
consume, when to publish the stream and when to rewind. Both the comment and
the allocated packet have one checked owner until publication or release.

A complete `NETSCAPE2.0` or `ANIMEXTS1.0` repeat record sets the loop count.
FFmpeg n8.1.1 accepts any eleven-byte application identifier in this position
and can obtain a count from bytes left behind by a short read. Other application
identifiers and incomplete repeat counts leave the existing loop count intact.
