# X Window Dump images

The `xwd_images` package builds the registered n8.1.1 XWD decoder and encoder in
Vive. Select it with FFmpeg's `--enable-libvive-xwd-images` after installing
the package headers and static library.

`wire.vive` names the X11 header and color fields and maps each of FFmpeg's
21 encoder pixel formats to its wire layout. `pixels.vive` handles active
scan lines, bitmap unit and bit ordering, explicit and systematic color maps,
and file padding. Color records address their declared pixel indices.
`decode.vive` and `encode.vive` borrow signed-stride planes, track the
allocated frame or packet, and publish it only when every row succeeds.
The host supplies the FFmpeg dimensions, allocator callbacks and buffer
views. Inputs may share storage with outputs in unused gaps between rows.
The encoder clears file and packet padding after checking the output span.

The independent C changes in `native-fixes.patch` can be applied to a
pristine n8.1.1 tree to compare corrected palette, bitmap ordering and row
padding behavior. The regular feature patch does not apply them.


## Check the registered codecs

Given stock and Vive FFmpeg builds, run:

```sh
python3 ports/ffmpeg/xwd_images/check.py --stock-build /path/to/stock --vive-build /path/to/vive
```

The 83 cases passed on Apple M5 Max (exit 0). Ten original X.org screens supplied the independent active pixels and palettes. The checks also exercise all 21 registered encoder formats, both byte orders and bit orders at 8-, 16- and 32-bit bitmap units, reordered indexed color records, and six malformed packets. The encoder's partial final scanline word is checked for zero padding. [Original X.org captures and study](../../../benchmarks/studies/ffmpeg/reservation_products/images/xwd/)
