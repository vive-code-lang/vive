# X Window Dump images

The `xwd_images` package builds the registered n8.1.1 XWD decoder and encoder in
Vive. Select it with FFmpeg's `--enable-libvive-xwd-images` after installing
the package headers and static library. The built-in XWD parser continues to
separate stream packets for the ordinary image demuxer.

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
