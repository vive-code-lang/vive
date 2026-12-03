-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Worker
import ViveProofs.Arithmetic.Floating.Typed
import ViveProofs.Arithmetic.Floating.Signed
import ViveProofs.Arithmetic.Floating.Unsigned
import ViveProofs.Arithmetic.Floating.Decimal.Columns
import ViveProofs.Arithmetic.Floating.Selection
import ViveProofs.Arithmetic.Floating.Options

/-!
# VC-007 · Binary32 and binary64

`decode_iff` describes the representation of each floating-point
value. `unpack_negate` gives the bit change of negation. `agrees_iff`
gives the arithmetic result policy. `nearestEven_iff` specifies the
rounding of any nonnegative rational number on a binary grid.

`pack_iff` identifies the unique rounded fields for any scaled rational
magnitude, including the subnormal grid, carry and overflow to infinity.
`binary_iff`, `fma_iff` and `convert_iff` give the reference bits for the
exact signed arithmetic on all inputs. Each has a matching `agrees`
theorem that allows any quiet NaN when the exact result is invalid.

`Calculates` describes evaluation of a nested floating formula on
ordered operands. Every arithmetic node rounds its own result.
`formula_iff` gives the reference value. With `Root.permitted`,
`Calculates.options` gives the full set of final encodings. An
invalid arithmetic result admits every quiet NaN, while transported
patterns and all other results have their reference bits.

`Decimal.ofDecimal_iff` specifies rounding from an original decimal
spelling, including digit separators, a fractional part and a signed
exponent. `Decimal.lexed` and `Decimal.mixed` apply to the lexer’s
floating tokens. `Decimal.floating_table` recovers the correctly
rounded bit pattern at each issued code attribute row.

`decode_pack_small_nat` proves exact representation of integers with
up to 24 magnitude bits in binary32 and 53 in binary64.
`widen_exact` preserves the exact dyadic value across widening, and
`convert_roundtrip` describes the bits after conversion back to the
source precision. `signedConvert_iff` gives nearest-even rounding on
every two’s-complement input, with positive zero and normal nonzero
results. `signedConvert_exact` identifies an exact representation
for inputs with a magnitude fitting the significand. `Unsigned.result`
interprets a signed dyadic value as an exact ratio and specifies its
unsigned ceiling or truncation. `Unsigned.domain` and `result_bound`
characterize the admissible encodings and guarantee a 64-bit result.

`sqrt_iff` and `sqrt_agrees` specify each square root by its squared
midpoints. `sqrt_positive_normal` covers every positive finite operand.

`advance_iff` characterizes the operands, reference result and full
successor of each floating instruction. `refusal_iff` and
`permitted_iff` specify raw bit limits and arithmetic NaN choices.
`machine_permitted_iff` gives the corresponding transition under the
language’s NaN rule. `Inputs.export_choice` tracks the selected
payload to a later raw-bit export.

`Sequence.certifyFile` validates straight-line floating workers of a
selected source graph. `Sequence.Worker.exec` gives termination and the
mathematical results for every declared input tuple. The corresponding
`completion_iff` characterizes all permitted choices throughout a run.

`reachable_floating` derives the mathematical prediction from typed
operands and preserves the complete physical frame invariant for
all permitted successors.
-/
