# AAC spectral tables and synthesis windows

`--enable-libvive-aac-math-tables` connects the floating and fixed cube-root tables, Kaiser–Bessel and sine synthesis windows, and the AAC gain tables to Surface. The Kaiser–Bessel window shares the port's Bessel I0 implementation. Other codecs that call FFmpeg's public window builders use the same workers.

The cube-root initializer first builds the odd powers in a binary64 workspace. It then writes the fixed or floating results back over that space in descending order, so unread coefficients survive. Builds configured with FFmpeg's precomputed tables continue to read them directly. The standalone FFmpeg host utilities can still generate those tables when cross-compiling.

From the repository root, compare two configured FFmpeg products with:

```sh
python3 ports/ffmpeg/aac/math_tables/check.py --stock "$stock" --vive "$checked" --out /tmp/vive-aac-tables
```

The probe compares every gain and cube-root coefficient, floating-point exception flags, and windows at 16 lengths under all four rounding modes. The decoder FATE suite and full-precision PCM comparisons exercise the same workers through ordinary AAC decoding.
