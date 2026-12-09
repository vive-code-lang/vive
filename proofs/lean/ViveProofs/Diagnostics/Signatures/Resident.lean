-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.SourceScope.Visibility

/-! Resident edit adapters consist of bounds checks, transfers, calls and returns. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

private theorem worker (ok : editWorker n spelling sym d kind = .ok pair) : Attached d pair.1 := by
  simp only [editWorker,pure_bind] at ok
  split at ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  cases kind with
  | slots | cell | view | array _ | ownedArray _ => cases Except.ok.inj ok; exact .fixed rfl rfl rfl
  | buffer | child =>
    cases Except.ok.inj ok
    refine .fixed rfl ?_ ?_
    · change ((_ ++ _ : Array Line).toList.all _) = true
      rw [Array.toList_append,List.all_append]
      rfl
    · change ((_ ++ _ : Array Line).toList.map Line.location) = List.replicate ((_ ++ _ : Array Line).size) _
      rw [Array.toList_append,List.map_append,Array.size_append]
      rfl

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
