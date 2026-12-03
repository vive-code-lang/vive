-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import Vive.Core.ExclusiveSlices

/-! Resident edit adapters consist of bounds checks, transfers, calls and returns. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices
open SourceRows (loop)

private theorem worker (ok : editWorker n spelling sym d kind = .ok pair) : Attached d pair.1 := by
  simp only [editWorker,pure_bind] at ok
  split at ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  cases kind with
  | slots | view => cases Except.ok.inj ok; exact .fixed rfl rfl rfl
  | buffer | child =>
    cases Except.ok.inj ok
    refine .fixed rfl ?_ ?_
    · change ((_ ++ _ : Array Line).toList.all _) = true
      rw [Array.toList_append,List.all_append]
      rfl
    · change ((_ ++ _ : Array Line).toList.map Line.location) = List.replicate ((_ ++ _ : Array Line).size) _
      rw [Array.toList_append,List.map_append,Array.size_append]
      rfl

private theorem read {e : String → String} (ok : (editWorker n spelling sym d kind).mapError e = .ok pair) :
    Attached d pair.1 := by
  apply worker (n := n) (spelling := spelling) (sym := sym) (d := d) (kind := kind)
  cases h : editWorker n spelling sym d kind <;> simp [h,Except.mapError] at ok
  rw [ok]

private abbrev State := MProd EditTargets (List (Proc × Option ResidentCall))

def Resident (scope : ProcedureScope) (q : Proc) :=
  ∃ origin name d, scope.resolve origin name = .ok d ∧ Attached d q

private def Safe (scope : ProcedureScope) (s : State) := ∀ w ∈ s.2, Resident scope w.1

private theorem resident {e : String → String}
    (ok : (editWorker n spelling sym d kind).mapError e = .ok pair) (from_ : scope.resolve origin spelling = .ok d) :
    Resident scope pair.1 := ⟨origin,spelling,d,from_,read ok⟩

private theorem push (hdr : Resident scope w.1) (prior : Safe scope ⟨ids,work⟩) : Safe scope ⟨ids',w :: work⟩ := by
  intro u member
  rcases List.mem_cons.mp member with rfl|older
  · exact hdr
  · exact prior _ older

theorem editors (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    ∀ w ∈ edits_, Resident scope w.1 := by
  unfold editTargets at ok
  obtain ⟨⟨seen,workers⟩,scan,done⟩ := Result.bind_ok ok
  have valid := loop (Safe scope) scan (by simp [Safe]) (by
    intro d _ v prior
    unfold Result.Ensures
    intro out step
    obtain ⟨state,body,step⟩ := Result.bind_ok step
    rw [←Array.forIn_toList] at body
    cases Except.ok.inj step
    refine loop (Safe scope) body prior ?_
    rintro site _ ⟨ids,work⟩ keep
    unfold Result.Ensures
    intro out one
    dsimp only at one
    repeat' first
      | (cases Except.ok.inj one
         first
           | exact keep
           | exact push (resident fresh (by assumption)) keep)
      | obtain ⟨_,fresh,one⟩ := Result.bind_ok one
      | simp only [pure_bind] at one
      | split at one)
  cases (Prod.mk.inj (Except.ok.inj done)).2
  exact valid

theorem edits (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    (edits_.map Prod.fst).all wide := by
  rw [List.all_eq_true]
  intro q member
  obtain ⟨pair,hit,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,_,_,_,site⟩ := editors ok _ hit
  exact site.wide

end ViveProofs.Diagnostics.Signatures
