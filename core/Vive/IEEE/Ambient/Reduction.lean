-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Formula.Meaning

/-!
# Stateful reduction of floating representations

The first input of each numerical expression is the accumulator.
The following inputs are the sample representations in their
declared order. The count is mathematical, so evaluation visits
exactly that many positions starting from the given index.
The numerical environment may change after each evaluation.
-/

namespace Vive.IEEE.Ambient.Reduction

open Formula (Run Host)

def operation (host : Host σ) (p : Precision) (term : Expression) (sum : Raw p) (words : List UInt64) : Run σ (Raw p) :=
  let inputs := .number p sum :: words.map (fun x => .number p (bits p x))
  let computation := Formula.meaning ⟨host,.driver,inputs⟩ p term
  fun st value after => computation.value st (.number value) after

def fold (host : Host σ) (p : Precision) (term : Expression) (samples : Nat → List UInt64)
    (index : Nat) (accum : Raw p) : Nat → Run σ (Raw p)
  | 0 => pure accum
  | n+1 => do
    let x ← operation host p term accum (samples index)
    fold host p term samples (index+1) x n

end Vive.IEEE.Ambient.Reduction
