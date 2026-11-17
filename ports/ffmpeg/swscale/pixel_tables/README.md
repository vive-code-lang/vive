# Palette and XYZ transformations

The scaler uses two kinds of color tables before or after resizing pixels.

* [Palette preparation](palette.vive) expands a user palette or an indexed RGB
  format into 256 entries. It computes YUV values from the context's signed
  coefficients and packs the RGB copy in the destination's order. A change to
  the palette between frames is visible on the next call.
* [XYZ conversion](xyz/transform.vive) handles XYZ12 to RGB48 and the reverse.
  It linearizes the three inputs using the context's gamma table, applies its
  signed 3×3 matrix, clips and encodes the result through the output table. The
  same procedure consumes big- and little-endian pixels. When displaced input
  and output share storage, it preserves the read/write order of the selected
  scalar or AArch64 callback.

The adapter installs both transforms in libswscale's ordinary callback table.
Its table initialization, including construction of the gamma curves, belongs
to FFmpeg's context setup.

After building separate stock and Vive libraries with the [registered media
build](../../upstream/media_build.py), run

```sh
python3 ports/ffmpeg/swscale/pixel_tables/check.py \
    --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The comparison checks both palette tables, reused contexts, direct XYZ
callbacks and public scaling with signed strides, slices and overlapping
allocations.
