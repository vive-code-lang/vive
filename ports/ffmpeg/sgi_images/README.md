# SGI image codec

Enable `--enable-libvive-sgi-images` when configuring FFmpeg. The registered SGI encoder and decoder use a shared 512-byte big-endian header layout. Vive selects the planar channel order and bottom-up row order, decodes verbatim and compressed rows, and partitions the encoder's 8- and 16-bit samples into literal and repeated runs. The encoder accepts packed RGB, RGBA and grayscale with either input byte order.

The decoder keeps each RLE read inside the row's declared offset and length. FFmpeg's original decoder read to the end of the packet and substituted zeros when a literal ended early. The optional `native-fixes.patch` provides an independent C reference for the bounded behavior. Valid rows may share compressed data or carry a terminating zero.

The checked encoder uses signed row displacements. The native encoder could wrap a valid negative stride into a roughly four-gigabyte pointer offset. The independent C patch corrects this calculation as well.

The checked drivers own each output until publication or discard. FFmpeg supplies its negotiated frame buffers, packet allocator and input format descriptor. A borrowed codec row contains its active samples. The frame may have a negative stride or several plane views of one buffer. Overlapping write regions and packet bytes are refused before decoding into them.

The 16-bit repeat decoder uses the row variant selected in the fixed-address SGI study. It selects the sample width once per compressed row and repeats a 16-bit value using 64- and 16-byte tiles, including an overlapping final tile on a sample boundary. The [historical selection](https://github.com/vive-code-lang/vive/tree/b1b9843b1/benchmarks/studies/ffmpeg/reservation_products/images/sgi-repeat) preserves the alternative implementations and their original provenance.

Run `python3 ports/ffmpeg/sgi_images/check.py --stock STOCK_BUILD --vive CHECKED_BUILD --samples FATE_SAMPLES/sgi` to compare registered packets and active frame bytes. The two builds need rawvideo, image2pipe and the checked build's vflip filter. The verifier also exercises shared strided planes, signed encoder and decoder strides, overlapping buffers, truncated RLE, acquisition failure and reuse of the decoder after a refused frame. Run `make -C CHECKED_BUILD fate-sgi SAMPLES=FATE_SAMPLES` for FFmpeg's SGI references.
