# Signed word operations

Use `sext dst value width` to read the low `width` bits as a signed integer and sign-extend it to a 64-bit Core word. Use `sar dst value count width` to shift that signed integer right before encoding it. The width is a literal `8`, `16`, `32` or `64`. The value and shift count can be words or literals. [Core arithmetic rules](../../spec/SPEC.md#typed-records-and-storage)

| Instruction | Signed calculation | Result word |
| --- | --- | --- |
| `sext out 0x80 8` | The sign bit is set, giving −128. | `0xffffffffffffff80` |
| `sar out 0x8000 16 16` | The count wraps modulo the width to zero. Sign extension gives −32,768. | `0xffffffffffff8000` |
| `sar out 0xfffd 1 16` | Shifting −3 by one bit rounds toward negative infinity, giving −2. | `0xfffffffffffffffe` |

## Check both C implementations

Run from `core/` with the [pinned toolchain](../../lean-toolchain), Python 3 and GCC with sanitizer support.

```sh
lake build vive nativeC
CC=gcc python3 bench/signed-words/check.py --sanitize
```

The [driver](check.py) checks reference execution against Python signed integers at each width, including boundary counts, and checks rejection of an unsupported width and a runtime width. It then runs the [C oracle](oracle.c) twice over all 8- and 16-bit inputs and sampled wider inputs. Expect two native summaries and one reference summary.

The first run allows the [C emitter](../../Vive/C/Word.lean) to use arithmetic right shift on targets where GCC or Clang implements it. The second defines `VV_SIGNED_PORTABLE` to exercise the unsigned shift and subtraction. In both paths, reducing the count modulo the width keeps the shift within the operand.
