-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Reachability
import ViveProofs.Arithmetic.Packed.Evaluation

/-!
# VC-001 · Fixed integers and packed words

`parseRange_iff` characterizes physical representation selection. `meaning`
specifies the resolved `int.*` instructions on mathematical values.
`eval_decoded` relates that specification to the executable evaluator.
`reachable_integer` derives operands from typing and carries the slot
invariant to the selected continuation. `execution_integer_iff` relates
that step to completed executions of the surrounding program.

For `lane.*`, `Packed.eval_field` gives the mathematical value of any
output digit. `Packed.eval_reduction` gives the low 64 bits of the sum
of digits or of full digit products.
-/
