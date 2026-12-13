-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Axis
import ViveProofs.Arithmetic.Packed.Admission
import ViveProofs.Arithmetic.BFloat16.Result
import ViveProofs.Arithmetic.Binary16.WidenResult
import ViveProofs.Arithmetic.Binary16.NarrowResult
import ViveProofs.Arithmetic.Binary16.RoundTrip
import ViveProofs.Arithmetic.Order.Result
import ViveProofs.Arithmetic.Order.Policy
import ViveProofs.Arithmetic.Floating
import ViveProofs.Arithmetic.IntegerToF32
import ViveProofs.Arithmetic.Conversion.Signed
import ViveProofs.Arithmetic.Conversion.Unsigned
import ViveProofs.Arithmetic.Word.Execution
import ViveProofs.Arithmetic.Word.LimbRemainder
import ViveProofs.Arithmetic.Word.Reciprocal
import ViveProofs.Arithmetic.Widening
import ViveProofs.Arithmetic.Static

/-!
# VC-001 and VC-007 · Numeric operations

`parseRange_iff` characterizes physical representation selection. `meaning`
specifies the resolved `int.*` instructions on mathematical values.
`static_reference` relates each static binary integer operation to the
encoded result or refusal of its fixed-integer Reference instruction.
`eval_decoded` relates that specification to the executable evaluator.
`widening_exact` and `widening_bits_exact` show that checked casts
and total promotions preserve the signed or unsigned input value.
`reachable_integer` derives operands from typing and carries the slot
invariant to the selected continuation. `execution_integer_iff` relates
that step to completed executions of the surrounding program.

`Word.reachable_binary` gives the operand values, exact result and successor
for every binary word instruction in a reachable typed frame. For `lane.*`,
`Packed.eval_field` gives the mathematical value of any output digit.
`Packed.eval_reduction` gives the low 64 bits of the sum
of digits or of full digit products.

`Word.LimbRemainder` proves the quotient estimate and single add-back
for one mathematical step of [unsigned limb division](../../../core/std/primitives.md#unsigned-limb-remainders).
The digit loop and its compiled code are outside this proof.

`Conversion.computes` identifies the status and designated result of
an acyclic numerical procedure by a decision tree on its input bits.
`Conversion.signed_result` applies this to the signed integer rounding
algorithm used by the standard library. `Conversion.unsigned_result`
gives exact ceiling, truncation and refusal for a binary64 input.

`Order.comparison_result` gives the numerical predicates and extrema
from the selected IEEE workers. `Order.pick_comm` proves bitwise
commutativity through unordered inputs and opposite signed zeros.
`Binary16.widen_result` proves that the selected widening workers
normalize subnormal inputs exactly and implement the three NaN policies.
Its `narrow_result` gives the unique nearest-even binary16 value from
binary32 or binary64, with raw payload or canonical NaN selection.
`raw_roundtrip` recovers every original bit, and `single_rounding`
exhibits a binary64 value above a midpoint that binary32 rounds down to it.
`BFloat16.widen_result` and `narrow_result` connect the 16-bit
field model, NaN policies and nearest-even rule to authored workers
including nested calls. `Conversion.program` follows the same transfer
and restoration of slots as the reference interpreter.

See `Arithmetic.Floating` for the binary32 and binary64 rules.
-/
