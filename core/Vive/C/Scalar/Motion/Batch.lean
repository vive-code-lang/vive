-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Advance

/-! A batch of initializers adds one recorded value at a time, in
    lexical order, before control transfers to the repeated body. -/
namespace Vive.C.Scalar.Motion

inductive Batch (keys : List Place) (a : Address) (dst : Need) : Need → List Action → Prop where
  | done (enough : n.covers dst) : Batch keys a dst n []
  | more (act : Update keys a n op next) (rest : Batch keys a dst next xs) : Batch keys a dst n (op :: xs)

def Batch.check (keys : List Place) (a : Address) (dst n : Need) :
    (xs : List Action) → Option (PLift (Batch keys a dst n xs))
  | [] => if h : n.covers dst then some ⟨.done h⟩ else none
  | op :: xs => do
    let step ← Update.check keys a n op
    return ⟨.more step.property (← check keys a dst step.val xs).down⟩

end Vive.C.Scalar.Motion
