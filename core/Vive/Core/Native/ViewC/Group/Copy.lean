-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Copy.Route
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Reference.FrameOccupancy.Layout

/-! The initializer and backedge both supply the two counters
    at a guarded byte map. Read the occupancy metadata maintained
    by the compiler and verify it at every matching comparison. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked}

def occupiedSlot (f : Member p texts) (pc i : Nat) (kind : Reference.FrameOccupancy.Composition.Layout) :=
  i < f.proc.decl.slots.length ∧ f.proc.occupiedAt pc i ∧
    Reference.FrameOccupancy.Composition.layout p.records (f.proc.decl.slots[i]?.getD default).ty = kind
instance : Decidable (occupiedSlot f pc i kind) := by unfold occupiedSlot; infer_instance

def copyInputs (f : Member p texts) (pc : Nat) :=
  let start := f.worker.params.length
  occupiedSlot f pc 0 .bytes ∧ occupiedSlot f pc 1 .bytes ∧ occupiedSlot f pc start .word ∧
    occupiedSlot f pc (start+3) .word ∧ occupiedSlot f pc (start+4) .word
instance : Decidable (copyInputs f pc) := by unfold copyInputs; infer_instance

def copySite (i j : Nat) : Option Instr → Bool
  | some (.step (.cmp .lt (.reg x) (.reg y)) ..) => x == i && y == j
  | _ => false

def copySupplies (f : Member p texts) (i j : Nat) :=
  ∀ pc ∈ List.range f.proc.code.size, copySite i j f.proc.code[pc]? → copyInputs f pc
instance : Decidable (copySupplies f i j) := by unfold copySupplies; infer_instance

structure CopyCheck (f : Member p texts) (t : C.Views.Copy.Plan) (i j : Nat) where
  route : C.Views.Copy.Check (C.Views.Program.resolve texts) f.worker t
  supplies : copySupplies f i j

def copyCheck? (f : Member p texts) (t : C.Views.Copy.Plan) (i j : Nat) : Option (CopyCheck f t i j) := do
  if h : copySupplies f i j then
    let route ← C.Views.Copy.check? (C.Views.Program.resolve texts) f.worker t
    return ⟨route,h⟩
  none

end Vive.Core.Native.ViewC.Group
