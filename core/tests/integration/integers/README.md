# Integers and ranges

`u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64` and `i64` specify fixed-width integers. A range specifies the legal values independently. The compiler chooses the smallest standard width that covers both endpoints, using a signed representation if the lower endpoint is negative. Specify a representation when the storage or interface requires one.

```vive
type Reading = range<-40,100>
type WireReading = range<-40,100,i32>

fn update(x:Reading, delta:Reading) -> result:WireReading
  next = x + delta
  return WireReading(next)
```

The addition refuses a sum outside the legal interval. Both arguments take one byte each in a record. The returned value occupies four bytes. In the generated C status interface the parameters are `int8_t`, `int8_t` and `int32_t *`. A refused operation preserves its destination. The generated C entry also refuses out-of-domain inputs before calling the worker.

Ordinary arithmetic is checked. Signed division truncates toward zero. Division or remainder by zero refuses. The signed minimum divided by -1 refuses, and its remainder is zero. A checked shift refuses a negative or out-of-width count, or a result outside the domain. Use `+%`, `-%` or `*%` for modular arithmetic, and `<<%` or `>>%` to mask the shift count. Signed right shift extends the sign bit. Bitwise and wrapping operations require an unrestricted result.

## Core instructions

| Instruction | Meaning |
| --- | --- |
| `int.set dst src` | Copy an integer of the same type or assign a literal that fits the destination. |
| `int.cast dst src ?` | Preserve the mathematical value or refuse. |
| `int.bits dst src` | Convert modulo the destination width. A negative source sign-extends when widened. |
| `int.add`, `sub`, `mul`, `div`, `rem`, `neg`, `shift_left`, `shift_right` | Checked result. Give an ordinary refusal edge. |
| `int.wrap_add`, `wrap_sub`, `wrap_mul`, `and`, `or`, `xor`, `shl`, `shr` | Fixed-width bit operations. |
| `int.eq`, `lt`, `le` | Compare equal-typed integer operands into a boolean. |

Each opcode uses the `int.` prefix. The destination comes first. A binary operand may be a literal of the selected representation. `word` retains the original unsigned Core operations. Integer conversions can target or read a word. A full unsigned octet remains the existing `u8` element type.

The [example](kernels.vive) exercises arithmetic, field projection, order, narrowing and refusal. From `core/` run `lake build vive nativeC` and `python3 tests/integration/integers/check.py`. Reference uses mathematical integers for checked operations. C uses integer overflow builtins and stages checked results until their domain tests succeed. These finite comparisons exercise both implementations. The scheduler theorem does not cover C lowering or the host compiler.
