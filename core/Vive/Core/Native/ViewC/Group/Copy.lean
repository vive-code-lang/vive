-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Copy.Route
import Vive.Core.Native.Transfers.Separation.Propagation
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Reference.FrameOccupancy.Layout

/-! The initializer and backedge both supply the two counters
    at a guarded byte map. Read the occupancy metadata maintained
    by the compiler and verify it at every matching comparison. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked}

def copyPair (f : Member p texts) : Transfers.Separation.Demand := ⟨f.proc.decl.name,0,1⟩

def copyPairs (ms : List (Member p texts)) :=
  ms.filterMap fun f => if f.worker.blocks.any (fun item => item.2 matches .copying _) then some (copyPair f) else none

theorem copyPair_mem {f : Member p texts} (has : f ∈ ms) (fetch : f.worker.fetch l = some (.copying t)) :
    copyPair f ∈ copyPairs ms := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp fetch
  have any : f.worker.blocks.any (fun item => item.2 matches .copying _) := by
    apply List.any_eq_true.mpr
    refine ⟨(l,.copying t),?_,rfl⟩
    rw [eq]
    simp
  exact List.mem_filterMap.mpr ⟨f,has,by simp only [any,↓reduceIte]⟩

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
