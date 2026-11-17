# Indexed color conversion

When input and output have the same dimensions, FFmpeg can turn each input byte into a palette index. Its unscaled selector uses this route for PAL8, RGB8, BGR8, byte-packed RGB4/BGR4 and GRAY8. The destination can be packed RGB/BGR with three or four bytes per pixel, or planar GBR with optional alpha. YA8 follows the separate [scaler input](../input/) and [output](../output/) paths.

[expand.vive](expand.vive) walks the slice using signed row strides. Packed output shares its row operation with the [public palette conversion functions](../registered/planes.vive). Planar output writes the G, B, R and alpha components into their respective destination planes. FFmpeg supplies the prepared 256-entry table for each slice. A new frame can change the palette without creating a new context.

The C adapter lends disjoint plane buffers to the checked slice. Raw callers can also point outputs into the index buffer or into each other. In that case Surface reads and writes the underlying addresses in the order required by the selected layout. A packed 32-bit pixel reads its whole palette entry before storing it. A packed 24-bit pixel can see an index changed by its preceding channel store.

Build with `--enable-libvive-swscale-palette` through the FFmpeg package harness. The comparison covers both public scaling APIs, frame-to-frame palette changes, signed and split slices, aliasing and guard pages. Supplying both FFmpeg executables also checks all 48 format conversions through the CLI.

```sh
python3 ports/ffmpeg/swscale/palette/check.py \
  --stock "$STOCK_BUILD" --vive "$CHECKED_BUILD" --link "$CHECKED_LIBRARIES" \
  --programs "$STOCK_BUILD/ffmpeg" "$CHECKED_BUILD/ffmpeg"
```
