# Sun Raster

Enable `--enable-libvive-sunrast` to use the checked Sun Raster image decoder and encoder. Vive reads and writes the big-endian file header, converts planar RGB palette entries to or from native ARGB, expands 1-bit and 4-bit indices, interprets 0x80 escapes and carries runs across file row boundaries. Raw input copies through the shared signed-stride rectangle operation. A packet may share an allocation with otherwise unused destination padding. The slower individual row operation handles that layout.

The checked encoder supports the four FFmpeg pixel formats and both values of its RLE option. Raw images pad odd scanlines with zero. RLE images repeat the last active byte into the pad and permit runs to cross to the next row. Both codecs own their FFmpeg output through checked publication or drop. The C boundary projects actual AVBuffer-backed row and palette views, allocates frames and packets, and makes shared output frames writable.

The independent native patch rejects truncated and oversized runs, rejects short raw images and overlapping active storage, initializes unfilled palette entries, and limits bit unpacking to the real image width. TIFF, IFF, experimental raster encodings and raw colormaps return FFmpeg's unsupported-feature status.
