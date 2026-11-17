# VVC slice headers

[slice.vive](slice.vive) reads and writes the same H.266 slice grammar. A
slice can carry its picture header or refer to a preceding picture-header NAL.
[geometry.vive](geometry.vive) resolves subpicture IDs, raster and rectangular
addresses, tile spans, and entropy entry offsets. [inter.vive](inter.vive)
handles reference lists, active pictures and weighted prediction. [filters.vive](filters.vive)
handles quantization, adaptive loop filters and deblocking. FFmpeg supplies the
typed raw structures, bit cursors, diagnostic callbacks and adjacent syntax
services.

A raster slice can span more than 256 tiles. The checked reader and the
[native correction](native-slice-geometry.patch) keep the full 16-bit count
and bound it by the number of tiles after the starting address. A count of
299 means the slice spans 300 tiles. The pinned reader stored 43 and silently
changed the header on its next write.

```sh
python3 ports/ffmpeg/h26x/vvc_cbs_slice/check.py "$STOCK_BUILD" "$CORRECTED_NATIVE_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use the pinned FFmpeg version for the stock control. Apply the native geometry
correction to the second build, and enable `--enable-libvive-vvc-cbs-slice`
in the third. All builds need the VVC parser, decoder, raw demuxer and muxer,
metadata filter, rawvideo encoder, framecrc muxer and scale filter.

The checker packs fixed fields and Exp-Golomb values independently. It records
the bit cursor, trace, outputs committed before an error and the bytes written
into short buffers. It checks both picture-header forms on real streams, edits
metadata, and runs the upstream VVC decoder references against their saved
expected frames.
