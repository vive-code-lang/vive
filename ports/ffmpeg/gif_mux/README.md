# GIF output format

The registered FFmpeg GIF muxer uses Vive to plan packet writes, locate graphics-control delays, choose the frame interval and construct the animation loop extension. FFmpeg retains the previous AVPacket until the next timestamp is available and owns AVIO writes and packet references. The output path reads the shared GIF wire layouts and advances past complete sub-block chains without copying packet data.

A leading NETSCAPE2.0 or ANIMEXTS1.0 loop block is replaced according to the muxer’s loop option. Other application extensions remain in the output. Presentation times are compared as signed 64-bit values before saturation to the 16-bit GIF delay field. A malformed first packet is refused before the screen is written, including when the trailer flushes the only held packet. The independent C changes in `native-fixes.patch` reproduce these results on pristine FFmpeg.

Both original FFmpeg 8.1.1 distributions built the checked muxer together with the GIF/TIFF LZW package. Each installation passed all thirteen upstream GIF references, including the complete lavf encode/demux/decode round trip. Tests through the public libavformat API cover the held packet, comments and extension chains, large timestamps, explicit loop/final-delay choices and failure at the trailer. Two paired changes in C and Vive lower the interval cap or flip the loop count to verify the actual registered paths.

`--enable-libvive-gif-mux` selects this implementation. The package requires the checked library and its generated value-result headers from `build.py`.
