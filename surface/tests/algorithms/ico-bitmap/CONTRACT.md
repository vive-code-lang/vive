# An ICO bitmap packet inside FFmpeg

FFmpeg n8.1.1 reads a 40-byte Windows DIB header and its image data into a new
packet, prefixed by a 14-byte BMP file header. The registered ICO demuxer then
updates the palette, pixel offset and height. The packet rewrite in
[`libavformat/icodec.c`](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/icodec.c#L191)
is the reference. Peter Ross's original implementation is LGPL-2.1-or-later.

Read the three fields before modifying the packet. The modular client
returns them in a copyable record. Read the DIB height and bit depth as
unsigned little-endian integers of 32 and 16 bits respectively.
A nonzero DIB palette overrides the directory. For
depths through eight, an unspecified palette defaults to one shifted by the
depth. Only that default is written back to the DIB. Match FFmpeg's exact
upper palette bound, including its refusal when the high bit is set. Halve
the captured height and write the BMP pixel offset on success. Return the
resolved depth and palette to the enclosing demuxer on success or refusal.
The first output word is 1 for success or 0 for an excessive palette.
The next two words carry depth and palette. The worker fails before the
first write if the packet has fewer than 54 bytes or the directory value
does not fit in 32 bits. PNG packets take FFmpeg's separate path.

The [literal outcomes](CASES.json) cover default and explicit palettes,
priority, unsigned heights, untouched bytes and the exact refusal boundary.
Compare each source and its relocated bundle through Reference and native
O0/O3. For application integration, compare complete packets, stream indices,
flags, codec parameters and terminal status with the stock demuxer. Include a
multi-image input, a PNG image, a truncated BMP and an excessive palette.
