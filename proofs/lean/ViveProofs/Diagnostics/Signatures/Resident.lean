-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.ExclusiveSlices

/-! Resident edit adapters consist of bounds checks, transfers, calls and returns. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices
open SourceRows (loop)

private theorem worker (ok : editWorker n spelling sym d kind = .ok pair) : wide pair.1 := by
  simp only [editWorker,pure_bind] at ok
  split at ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  cases kind <;> cases Except.ok.inj ok <;> rfl

private theorem read {e : String → String} (ok : (editWorker n spelling sym d kind).mapError e = .ok pair) :
    wide pair.1 := by
  apply worker (n := n) (spelling := spelling) (sym := sym) (d := d) (kind := kind)
  cases h : editWorker n spelling sym d kind <;> simp [h,Except.mapError] at ok
  rw [ok]

private abbrev State := MProd EditTargets (List (Proc × Option ResidentCall))

private def Safe (s : State) := (s.2.map Prod.fst).all wide

theorem edits (ok : editTargets records scope n stem procs = .ok (targets,edits_)) :
    (edits_.map Prod.fst).all wide := by
  unfold editTargets at ok
  obtain ⟨⟨seen,workers⟩,scan,done⟩ := Result.bind_ok ok
  have valid := loop (fun s => Safe s) scan rfl (by
    intro d _ v prior
    unfold Result.Ensures
    intro out step
    obtain ⟨state,body,step⟩ := Result.bind_ok step
    rw [←Array.forIn_toList] at body
    cases Except.ok.inj step
    refine loop (fun s => Safe s) body prior ?_
    rintro site _ ⟨ids,work⟩ keep
    unfold Result.Ensures
    intro out one
    dsimp only at one
    repeat' first
      | (cases Except.ok.inj one
         first
           | exact keep
           | have hdr := read fresh; simp only [ControlFlow.Yields,Safe,List.map_cons,List.all_cons,hdr,Bool.true_and]; exact keep)
      | obtain ⟨_,fresh,one⟩ := Result.bind_ok one
      | simp only [pure_bind] at one
      | split at one)
  cases (Prod.mk.inj (Except.ok.inj done)).2
  exact valid

end ViveProofs.Diagnostics.Signatures
