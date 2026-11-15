# GIF and TIFF LZW

The optional `libvive_lzw` package implements FFmpeg’s resumable LZW decoder and encoder. GIF supplies little-endian codes split across length-prefixed sub-blocks.

TIFF uses a continuous big-endian strip and increments its code width one entry earlier. Both use the same prefix dictionary, clear and end codes, and retain partial output across rows.

The encoder stores each nonliteral prefix/suffix key and its 12-bit code in one four-byte slot. The first 256 codes are already the literal byte values. Its 8,192 slots bound its table at 32 KiB. Its bit writer preserves the pending whole words and the reported byte count after every row. The decoder caches the last eight bytes of a dictionary word and links to the preceding chunk. Complete words expand directly into the caller’s row. A word crossing a row boundary resumes from its reverse stack. Three nonoverlapping views of one allocation hold the persistent state, dictionary and stack.

Configure FFmpeg with `--enable-libvive-lzw` to use the provider from the GIF and TIFF codecs. FFmpeg handles GIF frame disposal and palettes, TIFF strip/layout operations, and the ownership of packets, frames and codec contexts.
