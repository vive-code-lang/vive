-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Tiling.Syntax
import Vive.C.Views.Counted.Run

namespace Vive.C.Views.Tiling

def Strip.shape (t : Strip) (vars : Vars) :=
  t.guard_ = expected t.loop.index t.limits ∧ t.loop.index ≠ .name "aff_columns" ∧
    t.width.toNat > 0 ∧ t.loop.memo = none ∧ (∀ l ∈ t.limits, l.stride ≠ 0) ∧ vars.all (fun v => !(v.name.startsWith "aff_"))

instance : Decidable (Strip.shape t vars) := by unfold Strip.shape; infer_instance

def Strip.open? (s : Strip) (get : Scalar.Lookup) : Option (Option Counted.Cursor) := do
  let n ← value get (Counted.operand s.loop.limit)
  if ← test (bindColumns get n) s.guard_ then
    return some ⟨s.loop,0,n,0,some (enter s.width n 0)⟩
  return none

end Vive.C.Views.Tiling
