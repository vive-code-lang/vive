# AVInteger arithmetic

`--enable-libvive-avinteger` replaces all ten routines in FFmpeg 8.1.1’s `libavutil/integer.c`. Surface implements signed comparison and quotient/remainder, unsigned logical shifts, 128-bit modular arithmetic and scalar conversion. The C adapter copies the by-value `uint16_t[8]` structure to and from two machine words. The Surface boundary handles limb order on big-endian machines.

Run `make fate-integer` from an FFmpeg build configured with the provider. The additional `check.c` calls the same public C symbols and compares full-width results with the toolchain’s `__uint128_t` arithmetic. It includes carry and borrow across bit 64, signed ordering, both shift directions through the word boundaries, and positive-divisor division with positive and negative dividends. The original FFmpeg divider cannot negate its minimum signed dividend, so that case is excluded from the stock comparison.
