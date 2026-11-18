# JPEG 2000 decoder headers

The [decoder](../README.md) calls the marker readers from its Surface frame driver. `boxes.vive` finds the codestream and decodes JP2 palette, component mapping, color and resolution boxes. `headers.vive` walks the codestream, checks segment boundaries and order, and sets up the tile and packed-header streams.

- [Size](size.vive) selects dimensions, sampling and the output pixel format.
- [Coding](coding.vive) reads capabilities, coding styles, quantization and regions of interest.
- [Segments](segments.vive) reads progression changes, tile starts and auxiliary marker payloads.

The [adapter](j2k_marker_adapter.h) publishes validated values to FFmpeg's current main or tile structures. POC entries use temporary storage until the whole group validates. The AVPacket supplies the input bytes throughout the scan. The [public packet probe](../decoder/check.py) exercises truncated markers, packed headers and JP2 metadata, then checks recovery with a valid packet in the same decoder.
