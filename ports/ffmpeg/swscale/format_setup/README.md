# Public format and XYZ transform setup

The [context format policy](prepare.vive) resolves the legacy full-range YUV
spellings, records the missing channel in RGB0-family frames, and maps XYZ12
to the corresponding RGB48 wire layout while retaining its transform flags.
A repeated call preserves previously installed state.

[Transfer curves and matrices](curves.vive) produce the four XYZ/RGB tables
consumed by the pixel workers. A 12-bit input table maps to 16-bit color and
the reverse table maps back to 12 bits. The final integer follows the calling
thread's floating-point rounding mode. Ordinarily FFmpeg initializes the
shared tables once. A small build allocates a contiguous set per context and
can retry if allocation failed.

The stock differential checks every public pixel-format descriptor as source
and destination, both matrices, the complete tables in all four rounding
modes, and the allocation and sharing behavior. Build independent stock and
substituted libraries with the same size profile and run

```sh
python3 ports/ffmpeg/swscale/format_setup/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```
