-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Front
import Vive.C.Scalar.Motion.Batch

/-! The actions surrounding a for condition initialize or advance
    cached words and then set the lap variable. -/
namespace Vive.C.Scalar.Ordered

inductive Boundary where
  | reset
  | tick

def Boundary.code (b : Boundary) (c : Clock) : Action :=
  match b with
  | .reset => c.reset
  | .tick => c.tick

abbrev BatchSafe (c : Clock) (keys : List Place) (a : Address) (dest : Motion.Need) (ops : List Action) :=
  c.lap ∈ keys ∧ ApartFrom a c.lap (c.state ++ dest.cells) ∧ Stable a (.transfer ⟨[],ops,""⟩) c.cells

end Vive.C.Scalar.Ordered
