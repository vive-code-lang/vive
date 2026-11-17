# Registered PNG and APNG headers

The `libvive_png_writer` feature writes the PNG signature, image header, resolution, stereo, EXIF, ICC, palette, transparency, color chunks and IEND. Checked Vive selects the encoder layout and compression options, computes packet and ancillary buffer sizes, rejects a changed APNG palette, orders disposal/blend candidates, selects the shortest compressed candidate and schedules delayed APNG output. The encoder still uses FFmpeg's packet, frame, metadata and color-primary APIs and its zlib stream. The separate raster feature supplies row filtering, Adam7 gathering, compressed chunks and APNG inverse blending. [Header writer](headers.vive) · [Animation and allocation decisions](plan.vive) · [Raster](../README.md)

FFmpeg 8.1.1 writes adjacent mastering-display primary pairs two bytes apart. The checked writer reproduces the two overwritten y coordinates and carries forward the same four bytes from pHYs and IHDR. Its rational scaling and gamma calculations use the caller's binary64 rounding mode. The numeric comparison checks the emitted color fields against the native division, multiplication and `lrint` operations. [Rounding test](numeric.c)

The combined FFmpeg build enables `--enable-libvive-png-encoder --enable-libvive-png-writer`. Run the registered packet comparison from the raster guide. The following command also exercises FE_TONEAREST, FE_TOWARDZERO, FE_DOWNWARD and FE_UPWARD against the linked writer.

```sh
cc -std=c11 -O2 -frounding-math -I"$LINK" ports/ffmpeg/png_images/write/numeric.c \
  -L"$LINK" -lvive_png_writer -lm -o "$WORK/png-numeric"
"$WORK/png-numeric"
```
