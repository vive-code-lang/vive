# Porting scalar C functions to Surface

`scalar.py` asks Clang for the typed syntax tree of a C translation unit.
Choose the functions to expose. It translates their bodies and includes
directly called definitions as private Surface functions. The output can be
checked, edited and compiled with the existing Vive tools.

```sh
python3 ports/ffmpeg/authoring/lift/scalar.py "$ffmpeg/libavcodec/dcamath.h" \
    -I "$ffmpeg" -I "$configured" --prefix dca_ \
    --root norm__=normalize --root mul23 --root clip23 > /tmp/dca.vive
core/.lake/build/bin/vive check /tmp/dca.vive
```

Use the original include paths, target and macro definitions for the code you
intend to port. Pass extra flags as `--cflag=-DNAME=value` or
`--cflag=--target=...`. Check the portable C configuration when the normal
header selects architecture intrinsics. Retain the source's copyright and
license notice in the maintained Surface file.

For DSP loops, typed buffer reads and writes, nullable inputs, and overlapping
source and destination ranges, use the [buffer lifter](BUFFER_LOOPS.md).

The supported subset is pure integer arithmetic on 8-, 16-, 32- and 64-bit
types, including typedefs, constant and parameter reads, integer casts,
bitwise operations, shifts, comparisons, if/else, returns and direct calls.
Clang supplies the actual operand types after integer promotions. The lifter
preserves narrowing at the places that observe high bits and translates signed
right shift to `sar`. At the ABI, widen signed inputs by sign extension and
unsigned inputs by zero extension. Results use the same convention. Compare
on the inputs where the original C operation is defined.

An unsupported statement, value type, operation, global read or write,
indirect call, recursive call, or call without a source definition rejects
the translation. Pointers, loops, mutable locals, floating point, division,
remainder and inline assembly require other porting techniques. There is no
C fallback in the emitted module.

Run `python3 ports/ffmpeg/authoring/lift/check.py` for the mixed-width
differential. The [DTS fixed-point port](../../dca/fixed/README.md) compares a
fresh lift and its maintained Surface equivalent against the pinned C and
exercises the latter through the real encoder and decoder.
