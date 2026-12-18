# Packed integer lanes

Use `lane.*` to do the same unsigned operation on several fields of one 64-bit word. The width `k` is the final argument and must be a literal. Choose 8 for eight bytes, 16 for four halfwords or 32 for two integers. Lane zero occupies the least significant bits, so a little-endian load places the first byte in lane zero.

## Pack the same field from eight bytes

Choose the [bit_unpack module](bit_unpack.vive) when each byte
contains a flag, a color or another short unsigned field.
`bits_gather_lanes` places the low bits of the eight bytes next to
each other, starting with the least significant byte.
`bits_spread_lanes` puts each field back in its own zero-filled byte.

Save this program as `nibbles.vive` and run `./vive run nibbles.vive`.

<!-- vive:check -->
```vive
import std.bit_unpack (bits_gather_lanes, bits_spread_lanes)

pub fn main():word
  packed := bits_gather_lanes(0x1716151413121110, 4)
  return bits_spread_lanes(packed, 4)
```

Here `packed` is `0x76543210`. The result is
`0x0706050403020100` (506097522914230528). The high four bits of each byte
are discarded. The width can be a runtime value. Zero produces
zero, eight returns the input unchanged and larger widths refuse.
With width one, the result of gathering is an eight-bit bitmap.

For **four bytes**, use `bits_gather_lanes32` and
`bits_spread_lanes32`. They take and return a word, use just its
low 32 bits and clear its high 32 bits. With the same input and width
as above, gathering returns `0x3210` and spreading returns
`0x03020100`. Width one packs four flags into the low four bits.

## Gather strided fields

Import `bit_unpack` to use
`expand StrideFields value width stride packing carrier kept` on a word. Choose `true` to gather fields or `false` to spread
them. Supply the carrier, such as `word` for 64 bits. Omit `kept` to
keep one field per group.

<!-- vive:check -->
```vive
import std.bit_unpack (StrideFields)

pub fn main():word
  fields := 0x76543210
  expand StrideFields fields 4 4 true u32 2
  expand StrideFields fields 4 4 false u32 2
  return fields
```

Each group contains four nibbles. Gathering its first two nibbles gives
`0x5410`. Spreading places them back in `0x00540010`.

Let `W` be the carrier width. Bits above it are discarded. A zero
stride refuses before the edit, and a stride larger than `W` gives zero.
Otherwise, round `max(width, 1)` up to a power of two and clip it to
`W / stride` to get the field size `f`. In group `g`, gathering moves
bit `g * stride * f + i` to `g * kept * f + i` for `0 ≤ i < kept * f`.
Spreading reverses that move. All other result bits are zero.
The caller must supply a power-of-two stride and a retained count from
zero through the stride.

If you change the example’s field width from 4 to 9, rounding and
clipping give 8 bits per field. One group fills the 32-bit carrier.
Both directions keep the low 16 bits and clear the rest, giving `0x3210`.

## Sum the absolute differences between bytes

Save this Surface module as `pixels.vive`. The built-in `word` type accepts every packed byte pattern.

<!-- vive:check -->
```vive
module pixels
arithmetic trap
pub fn main(val a:word, val b:word):word
  return lane.reduce_add(lane.absdiff(a, b, 8), 8)
```

From the repository root, after [building the compiler](../../surface/README.md), run the module. Adjust the path if you saved it elsewhere.

```sh
./vive run pixels.vive --entry main --inputs 255 256
```

The JSON reports `"value":256`. The inputs are only one apart as whole words, but their low two bytes both differ. The [source-form check](../tests/integration/source_forms/frame_places/exports.py) exercises these inputs and checks that using a variable as the width is rejected.

| From least to most significant | Lane 0 | Lane 1 | Lanes 2–7 |
| --- | ---: | ---: | ---: |
| `a = 255` | 255 | 0 | 0 |
| `b = 256` | 0 | 1 | 0 |
| `lane.absdiff(a,b,8)` | 255 | 1 | 0 |

`lane.reduce_add` adds all eight differences into a single word, so the result is 255 + 1 = 256. For a pixel block, [motion comparison](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/me_cmp/pixels.vive) uses the same two operations on successive loads.

## Use a framed procedure

In a logical frame with fixed `u64` inputs, convert each packed input to `word` and convert the reduced result back to `u64`.

<!-- vive:check -->
```vive
fn distance(a b:u64) -> score:u64
  delta := lane.absdiff(word(a), word(b), 8)
  return u64(lane.reduce_add(delta, 8))
```

In a physical Core frame, give the destination first and the lane width last.

<!-- vive:check -->
```vive
proc distance in a:word b:word out?:word ok = out err =
  locals delta:word
  lane.absdiff delta a b 8
  lane.reduce_add out delta 8
  return ok
end
```

## Choose the operation

| Operation | Result at width `k` |
| --- | --- |
| `lane.add(a,b,k)`, `lane.sub(a,b,k)`, `lane.mul(a,b,k)` | Wrap each field modulo 2ᵏ. |
| `lane.add_sat(a,b,k)`, `lane.sub_sat(a,b,k)` | Clamp each result to [0, 2ᵏ − 1]. |
| `lane.min(a,b,k)`, `lane.max(a,b,k)`, `lane.absdiff(a,b,k)` | Take the unsigned minimum, maximum or absolute difference in each field. |
| `lane.avg(a,b,k)`, `lane.avg_up(a,b,k)` | Round the exact mean down or up. |
| `lane.shl(a,n,k)`, `lane.shr(a,n,k)` | Shift all lanes logically by the same scalar count `n mod k`. |
| `lane.splat(x,k)` | Broadcast the low `k` bits. |
| `lane.widen_lo(a,k)`, `lane.widen_hi(a,k)` | Select the lower or upper half of the fields and zero-extend each to width `2k`. |
| `lane.pack(a,b,k)` | Keep the low `k` bits of each `2k`-bit field. Place the fields from `a` below those from `b`. |
| `lane.reduce_add(a,k)`, `lane.dot(a,b,k)` | Sum the fields or their full-width products modulo 2⁶⁴. |

When an intermediate sum needs more than `k` bits, widen before adding, then pack once the result fits. The [half-pixel predictor](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/hpel/rows.vive) widens inputs before averaging and packing them. For a dot product, `lane.dot` preserves each full product until the word reduction. Multiplying first with `lane.mul` truncates each product to `k` bits.

## Load, store and check the result

A packed value uses the ordinary word calling convention. The lane operations are total and act on words. Loads and stores check the extent of the whole field, and a store also checks its value width. A grouped store publishes one complete field. If a short row must publish its valid prefix, first try a checked call window for the group, then process one element at a time if the window is refused.

The interpreter and constant folder share the [lane model](../Vive/Core/IR/Lanes/Model.lean). The [packed call reader](../Vive/Core/IR/Lanes/Syntax.lean) checks operand count and width. The [reader proofs](../Vive/Core/IR/Lanes.lean) identify the opcode for each spelling and the width for each accepted literal. The [C emitter](../Vive/C/Lanes.lean) uses vector operations on little-endian Clang targets and unsigned shifts and arithmetic on other targets. Clang chooses the machine instructions. Both paths use ordinary word alignment. Defining `VV_LANES_PORTABLE` selects the scalar C implementation.

From the repository root, run `./dev check loops --test core/tests/integration/typed_lanes/words.py` to build the tools and run the [word checks](../tests/integration/typed_lanes/words.py). The client runs the [word fixture](../tests/integration/typed_lanes/words.vive) in Reference and both C paths. It checks all three widths, including short destinations, against independent integer calculations.

### Check the C helper in Lean

`ViveProofs.Renderer.Words.Readback.parses` proves the scalar expression emitter preserves both operand trees for every word binary operator. This covers packed calls, signed shifts, high products, three-way comparison and infix arithmetic, across arbitrary slots and literal values. A helper name prefix must be empty or a C identifier. Given the words at the two operands, `Readback.evaluates` proves the emitted expression evaluates to the Core result. [Expression theorem](../../proofs/lean/ViveProofs/Renderer/Words/Readback.lean)

For a packed operation or signed shift, `Renderer.Words.Emission.issued` proves the complete assignment and following jump emitted by `Instructions.emitOp` reparse at any position inside the worker. With corresponding input words and a writable word destination, `Emission.step` derives both the next Reference state and the exact C store update. The same theorem covers other binary operations when the emitter selects its ordinary scalar path. [Selection and statement proof](../../proofs/lean/ViveProofs/Renderer/Words/Emission.lean)

The worker validator looks up each packed call by its full C identifier. For an inspected worker, `ViveProofs.Renderer.Packed.image` proves its translation unit contains a matching definition with the specified result on both compiler paths. `Packed.group` covers every member of a linked group, including recursive calls. `Packed.inlined` connects the value used in the worker proof to evaluation of the supplied helper body after both argument conversions. [Call linkage](../../proofs/lean/ViveProofs/Renderer/Packed.lean) · [Inspected worker](../Vive/Core/Native/ScalarC/Image.lean)

For a supplied helper definition, `Vive.C.Scalar.Packed.Matches` checks the function name, operand types and both implementations. `ViveProofs.Renderer.Packed.meaning` relates execution to the mathematical field rules for either outcome of the compiler directive. The vector reader models little-endian Clang's extended vectors, with scalar broadcast, element-width arithmetic, comparison masks and both evaluated arms of a vector conditional. It checks the vector type widths, field order in each whole-vector copy, shuffle indices and the intermediate widths of a reduction. The model assumes the declared Clang intrinsic semantics and the target's little-endian layout. [Paired theorem](../../proofs/lean/ViveProofs/Renderer/Packed/Helper.lean) · [Vector reader](../Vive/C/Scalar/Packed/VectorParser.lean) · [Reduction and placement](../../proofs/lean/ViveProofs/Renderer/Packed/Vector/Result.lean)

`Vive.C.Scalar.Packed.readLoop` reads the scalar branch of a supplied helper definition. It checks the word parameters, loop counter and accumulator, then parses the field initializers and the expression used to update the accumulator. For every operation and width in the table, `ViveProofs.Renderer.Packed.inspected` proves that a matching loop executes to the Reference word for all pairs of 64-bit inputs. The proof identifies each field with a digit in base 2ᵏ and proves the effect of every iteration on the accumulated word. It covers the promotion and conversion rules on a target with 32-bit `unsigned int` and standard exact-width types. [C loop reader](../Vive/C/Scalar/Packed/Portable.lean) · [Loop invariant](../../proofs/lean/ViveProofs/Renderer/Packed/Loop.lean) · [Mathematical field rules](../../proofs/lean/ViveProofs/Arithmetic/Packed/Meaning.lean)

The downward mean adds the common set bits to half the differing bits. The upward mean subtracts half the differing bits from the union. `mean_floor` and `mean_ceil` prove these identities for arbitrary natural numbers. For the two reductions, the loop proof establishes the sum of complete terms modulo 2⁶⁴, including both full 32-bit products when `k = 32`. [Mean identities](../../proofs/lean/ViveProofs/Arithmetic/Packed/Mean.lean) · [Field arithmetic](../../proofs/lean/ViveProofs/Renderer/Packed/Point.lean)
