-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bound.Provider
import Vive.Core.ExclusiveSlices.Parameters

/-! When no leading argument is an exclusive child, the primary
    procedure keeps its frame while its body can call newly
    generated slice workers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core ExclusiveSlices
open Result (bind_ok)

private theorem primary (empty : NoChildren d) (hit : lowerProc rs scope ids edits n pairs bound d = .ok group) :
    Same d group.worker := by
  have empty : children d = [] := List.isEmpty_iff.mp empty
  simp only [lowerProc,empty,List.isEmpty_nil,↓reduceIte,pure_bind] at hit
  repeat' first | split at hit | contradiction | obtain ⟨_,map,hit⟩ := bind_ok hit
  cases hit
  refine ⟨rfl,fun quiet => idle_rows map ?_⟩
  intro ln mem
  rw [Early.idle (quiet.limbs _ mem)]; rfl

theorem slices (m : d ∈ p.procs) (empty : NoChildren d)
    (hit : lower p hs ext name replay = .ok (q,ws,owner,residents)) : Retained d q.procs := by
  simp only [lower,pure_bind] at hit
  split at hit
  · obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨⟨_,_⟩,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    obtain ⟨groups,run,hit⟩ := bind_ok hit
    have map := Linked.mapped _ _ run
    obtain ⟨group,go⟩ := map.1 d m
    have present := (map.2 group).mpr ⟨d,m,go⟩
    have old := primary empty go
    cases hit
    exact ⟨group.worker,List.mem_append_right _ (List.mem_flatMap.mpr ⟨group,present,.head _⟩),old⟩
  · cases hit; exact .here m

end ViveProofs.CoreSyntax.StorageOp.Bound
