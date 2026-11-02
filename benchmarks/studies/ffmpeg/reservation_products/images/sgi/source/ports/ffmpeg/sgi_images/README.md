# SGI image codec

Enable `--enable-libvive-sgi-images` when configuring FFmpeg. The registered SGI encoder and decoder use a shared 512-byte big-endian header layout. Vive selects the planar channel order and bottom-up row order, decodes verbatim and compressed rows, and partitions the encoder's 8- and 16-bit samples into literal and repeated runs. The encoder accepts packed RGB, RGBA and grayscale with either input byte order.

The decoder keeps each RLE read inside the row's declared offset and length. FFmpeg's original decoder read to the end of the packet and substituted zeros when a literal ended early. The optional `native-fixes.patch` provides an independent C reference for the bounded behavior. Valid rows may share compressed data or carry a terminating zero.

The checked encoder uses signed row displacements. The native encoder could wrap a valid negative stride into a roughly four-gigabyte pointer offset. The independent C patch corrects this calculation as well.

The checked drivers own each output until publication or discard. FFmpeg supplies its negotiated frame buffers, packet allocator and input format descriptor. A borrowed codec row contains its active samples. The frame may have a negative stride or several plane views of one buffer. Overlapping write regions and packet bytes are refused before decoding into them.
