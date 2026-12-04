-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Mapping.Fast
import Vive.Core.Native.Transfers.Separation.Propagation
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Native.ViewC.Group.Occupancy

/-! The initializer and backedge both supply the two counters
    at a guarded byte map. Read the occupancy metadata maintained
    by the compiler and verify it at every matching comparison. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked}

def copyPair (f : Member p texts) : Transfers.Separation.Demand := ⟨f.proc.decl.name,0,1⟩

def transfers : C.Views.Block → Bool
  | .copying _ => true
  | .mapping q => q.memcpy
  | _ => false

def copyPairs (ms : List (Member p texts)) :=
  ms.filterMap fun f => if f.worker.blocks.any (fun item => transfers item.2) then some (copyPair f) else none

theorem transfer_mem {f : Member p texts} (has : f ∈ ms) (fetch : f.worker.fetch l = some b) (demand : transfers b) :
    copyPair f ∈ copyPairs ms := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp fetch
  have any : f.worker.blocks.any (fun item => transfers item.2) := by
    apply List.any_eq_true.mpr
    refine ⟨(l,b),?_,demand⟩
    rw [eq]
    simp
  exact List.mem_filterMap.mpr ⟨f,has,by simp only [any,↓reduceIte]⟩

theorem copyPair_mem {f : Member p texts} (has : f ∈ ms) (fetch : f.worker.fetch l = some (.copying t)) :
    copyPair f ∈ copyPairs ms := transfer_mem has fetch rfl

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
