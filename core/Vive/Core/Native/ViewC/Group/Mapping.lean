-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Mapping.Check
import Vive.Core.Native.ViewC.Group.Copy

/-! The map header reads the two descriptors, limit and counters.
    A captured word occupies an additional input parameter. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Mapping (Plan)
variable {p : Checked}

def mapSupplies (f : Member p texts) (t : Plan) (i j : Nat) :=
  let start := f.worker.params.length
  let dst := t.guard_.dst
  (t.memcpy → dst = 1) ∧ ∀ pc ∈ List.range f.proc.code.size, copySite i j f.proc.code[pc]? →
    (occupiedSlot f pc 0 .bytes ∧ occupiedSlot f pc dst .bytes ∧ occupiedSlot f pc start .word ∧
      occupiedSlot f pc (start+1) .word ∧ occupiedSlot f pc (start+2) .word) ∧
    (t.binding.captured.isSome → occupiedSlot f pc (dst+1) .word)
instance : Decidable (mapSupplies f t i j) := by unfold mapSupplies; infer_instance

structure MapCheck (f : Member p texts) (t : Plan) (i j : Nat) where
  route : C.Views.Mapping.Check (C.Views.Program.resolve texts) f.worker t
  supplies : mapSupplies f t i j

def mapCheck? (f : Member p texts) (t : Plan) (i j : Nat) : Option (MapCheck f t i j) := do
  if h : mapSupplies f t i j then
    let route ← C.Views.Mapping.check? (C.Views.Program.resolve texts) f.worker t
    return ⟨route,h⟩
  none

end Vive.Core.Native.ViewC.Group
