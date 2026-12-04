-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Mapping.Check
import Vive.Core.Native.ViewC.Group.Copy

/-! The map header reads the two descriptors, limit and counters.
    A captured word occupies an additional input parameter. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Mapping (Plan)
variable {p : Checked}

def mapSupplies (f : Member p texts) (t : Plan) (i j : Nat) :=
  ∀ pc ∈ List.range f.proc.code.size, copySite i j f.proc.code[pc]? →
    copyInputs f pc ∧ (t.binding.captured.isSome → occupiedSlot f pc 2 .word)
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
