# Signed word operations

`sext dst value width` interprets the low `width` bits as a two’s-complement integer and sign-extends it to a full 64-bit word. `sar dst value count width` shifts the same integer right by `count % width`, rounding toward negative infinity, and returns its full 64-bit encoding. Both take a literal width of `8`, `16`, `32` or `64`; the value and count may be word registers or literals. For example, `sar out 0x8000 16 16` produces `0xffffffffffff8000`, and `sar out 0xfffd 1 16` produces `0xfffffffffffffffe`.

The reference computes the result with mathematical integers. For GCC and Clang targets with arithmetic signed right shift, native C copies the low bits into the corresponding exact-width signed type and shifts with a masked count. These exact-width C types have no padding and use two’s complement. Every other target, and builds that define `VV_SIGNED_PORTABLE`, use an unsigned shift and subtraction. Neither path negates a signed minimum or shifts by the type width.

From `core/`, `python3 bench/signed-words/check.py --sanitize` compares both native paths over every 8- and 16-bit input and samples 32- and 64-bit inputs. It also compares the checked reference interpreter to Python signed integers. These are executable comparisons of the C renderer and the reference model.
