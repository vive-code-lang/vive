-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.IR.Comparison

namespace Vive.Core.Range

/-- The strict arm of either comparison establishes `index < limit`. -/
def indexLimit? : Instr → Option (Nat × Nat)
  | .step (.cmp fn (.reg i) (.reg j)) .. => fn.strictCandidate? i j
  | _ => none

namespace Search

/-- These bounds limit candidate enumeration. Each selected use still
    requires a certificate from its analysis. -/
def eligible (proc : CheckedProc) : Bool :=
  proc.code.size ≤ 96 && proc.decl.args.length + proc.decl.locals.length ≤ 32

def limit := 8

/-- Distinct operand pairs, in first-use order. -/
@[inline] def pairs (code : Array Instr) (read : Instr → Option (Nat × Nat)) :=
  (code.filterMap read).toList.eraseDups

@[inline] def anySite (code : Array Instr) (admitted : Nat → Instr → Bool) : Bool := Id.run do
  for h : pc in [:code.size] do
    if admitted pc code[pc] then return true
  return false

end Search
end Vive.Core.Range
