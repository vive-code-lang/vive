# MPEG audio decoder tables

The fixed and float decoders share the Layer III Huffman codebooks, long-band offsets and escape requantization tables. `common.vive` maps the MPEG pair symbols and builds the band offsets. FFmpeg’s VLC library packs the pair and count1 codebooks into its own lookup format. `requant.vive` builds each decoder’s 512 × 16 small-magnitude table, its magnitude-one column, the shared escape exponents and mantissas, and the low-sampling-frequency intensity-stereo coefficients.

The registered decoder preserves the platform’s `cbrt`, `exp2` and floating-point rounding mode. A build with `--enable-hardcoded-tables` uses FFmpeg’s build-time power constants. The standalone fixed decoder runs the same Surface power and MDCT-window constructors on the build host and embeds their little-endian bytes. It needs no table initializer or FFmpeg library at playback.

Compare all entries with an original FFmpeg 8.1.1 build under each IEEE rounding mode.

```sh
python3 ports/ffmpeg/mpaudio/tables/check.py --stock /path/to/stock/build --work /tmp/mpa-tables
```

The oracle also compares the packed VLC entries, codebook pointers and scale-factor band offsets against the original decoder after initialization. Supply `--generated /path/to/exports` to repeat this comparison on another architecture.
