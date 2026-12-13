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

def copyInputs (f : Member p texts) (pc : Nat) :=
  let start := f.worker.params.length
  occupiedSlot f pc 0 .bytes ∧ occupiedSlot f pc 1 .bytes ∧ occupiedSlot f pc start .word ∧
    occupiedSlot f pc (start+3) .word ∧ occupiedSlot f pc (start+4) .word
instance : Decidable (copyInputs f pc) := by unfold copyInputs; infer_instance

def copySite (i j : Nat) : Option Instr → Bool
  | some (.step (.cmp .lt (.reg x) (.reg y)) ..) => x == i && y == j
  | _ => false

end Vive.Core.Native.ViewC.Group
