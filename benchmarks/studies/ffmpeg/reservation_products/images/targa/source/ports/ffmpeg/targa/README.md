# Truevision Targa and CineWave Y216

The registered Targa image decoder reads the wire header and palette in Vive. It maps interleaved input lines to their destination rows, including bottom-up and right-origin images. The RLE reader carries the rest of a packet across row boundaries. It checks the entire literal span or repeat seed before borrowing the output range. Right-origin 15-bit and 16-bit images use the same two-byte pixel operation.

The checked encoder writes the palette, chooses literal and repeated packets, and falls back to raw rows if compressed pixels exceed FFmpeg’s native limit. The completed packet includes the Truevision footer. The shared byte-copy and repeat-prefix procedures operate on bounded row views. A nominal checked packet or frame is consumed once when published or discarded. FFmpeg allocates backing buffers and supplies their active plane views. Decoder writes reject short, read-only or overlapping output and copy shared storage before modifying it.

Pinnacle CineWave Y216 is a separate QuickTime codec. Its checked reader unpacks little-endian U, Y0, V and Y1 words into native-endian planar YUV422P16. A source row rounds up to four packed pixels. The active planes include the last luma and chroma samples of odd-width pictures. The input extent check uses the full packet size before allocating a frame.

Use the FFmpeg configure option `--enable-libvive-targa`. The native reference patch repairs truncated RLE payloads, 15-bit horizontal orientation and odd-width CineWave decoding and validates writable frame storage. The checked implementation is reached by the ordinary Targa decoder, Targa encoder and CineWave decoder.
