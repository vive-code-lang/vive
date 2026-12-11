-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.SourceScope.Visibility

/-! Resident edit adapters consist of bounds checks, transfers, calls and returns. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

theorem attached_wrapper (w : Wrapper) (d : Proc) : Attached d (w.install d) := by
  have rows : ∀ row ∈ w.code.lines d, multiple row.words ∧ row.location = d.location := by
    intro row mem
    simp only [AdapterBody.lines,Array.mem_toArray,List.mem_append,List.mem_map,List.mem_cons] at mem
    rcases mem with ⟨_,_,rfl⟩ | rfl | ⟨_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩
  refine ⟨⟨List.all_eq_true.mpr ?_,fun row hit => (rows row hit).2⟩,rfl⟩
  exact fun row hit => (rows row (by simpa [Wrapper.install] using hit)).1

private theorem worker (ok : editWorker n spelling sym d kind = .ok pair) : Attached d pair.1 := by
  obtain ⟨v,r⟩ := pair
  obtain ⟨_,_,_,_,rfl⟩ := edit_installed ok
  exact attached_wrapper _ _

def Resident (scope : ProcedureScope) (q : Proc) :=
  ∃ origin name d, scope.resolve origin name = .ok d ∧ Attached d q

theorem editors (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    ∀ w ∈ edits_, Resident scope w.1 := by
  intro entry mem
  obtain ⟨_,_,_,_,_,resolve,made⟩ := editTargets_produced ok entry mem
  obtain ⟨_,resolve⟩ := ProcedureScope.resolveCall_origin resolve
  exact ⟨_,_,_,resolve,worker made⟩

theorem edits (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    (edits_.map Prod.fst).all wide := by
  rw [List.all_eq_true]
  intro q member
  obtain ⟨pair,hit,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,_,_,_,site⟩ := editors ok _ hit
  exact site.wide

end ViveProofs.Diagnostics.Signatures
