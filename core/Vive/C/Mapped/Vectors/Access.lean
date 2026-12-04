-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Execution

/-! Execute the guarded exchange of two locations. Values are read
from the original vector before either location is overwritten. -/
namespace Vive.C.Mapped.Vectors

open Body (Cells Point)
open Vive.Core.IR (Arg)

def exchange (cells : Cells) (i : Nat) (b : Dense) (k : Nat) (dst : Nat) : Option Cells := do
  let x ← Body.word cells (.reg dst)
  if h : k < b.values.size then
    let old := b.values[k]
    let updated := {b with values := b.values.set k x}
    return Body.put (Body.put cells i (.vector updated)) dst (.word old)
  else none

def swap (cells : Cells) (i : Nat) (b : Dense) (k j : Nat) : Option Cells :=
  if hk : k < b.values.size then
    if hj : j < b.values.size then
      some (Body.put cells i (.vector {b with values := b.values.swap k j}))
    else none
  else none

def edit (cells : Cells) (src : Nat) (b : Dense) (at_ : Arg) (other : Target) (yes no : String) : Option Point := do
  let i := (← Body.word cells at_).toNat
  if i < b.storage.len then
    match other with
    | .slot d => return ⟨yes,← exchange cells src b i d⟩
    | .cell y =>
      let j := (← Body.word cells y).toNat
      if j < b.storage.len then return ⟨yes,← swap cells src b i j⟩
      else return ⟨no,cells⟩
  else return ⟨no,cells⟩

end Vive.C.Mapped.Vectors
