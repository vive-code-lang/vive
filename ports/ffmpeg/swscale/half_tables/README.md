# Binary16 interchange

FFmpeg 8.1.1 shares its half-float conversion headers between libavutil, libswscale and libavcodec. The `sws-half` package preserves the table structs and the two inline conversion signatures.

- With `HAVE_FAST_FLOAT16`, [native.vive](native.vive) converts between the binary16 and binary32 encodings. Clang can inline both operations into the caller. This matters for signaling NaNs. The native driver can preserve their original representation across a combined widen/narrow pair, while a separately observed conversion can quiet them.
- With software conversion, [tables.vive](tables.vive) builds FFmpeg’s mantissa, exponent, offset, base and shift tables in their original byte order. Its checked lookups preserve the software implementation’s rounding and NaN behavior.

[check.py](check.py) compares both configured and software tables, every half encoding, observed and combined round trips, independent binary32 inputs and floating flags under all four rounding modes. Supply `--stock`, `--vive` and `--link` paths to an unmodified FFmpeg build, the registered build and the checked library directory. Use `--cflag=-march=native` when comparing builds configured for that CPU.

[codec_check.py](codec_check.py) accepts the same three paths for builds with the PHM encoder and decoder enabled. It compares complete packets and visible decoded pixels from grayscale and planar RGB frames. Independently constructed little- and big-endian packets include all binary16 encodings, including signaling NaNs that ordinary encoding can quiet.
