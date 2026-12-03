-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin

/-! Staged successful results are published by moves before the original return. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ControlFlow
open SourceRows (All loop loop')

private abbrev State := MProd (Array Line) (Array Nat)

theorem staged (ok : StagedResults.expand d = .ok out) : Retains d out := by
  simp only [StagedResults.expand,pure_bind,Std.Range.forIn'_eq_forIn'_range'] at ok
  split at ok <;> try {cases Except.ok.inj ok; exact Retains.refl _}
  rcases selected ok with ok | ok <;> try {cases Except.ok.inj ok; exact Retains.refl _}
  rcases selected ok with ok | ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  rcases selected ok with ok | ok <;> try contradiction
  obtain ⟨state,run,done⟩ := Result.bind_ok ok
  have rows := loop' (fun v : State => All (Positioned d) v.1) run All.empty (by
    rintro i h ⟨body,starts⟩ prior
    unfold Result.Ensures
    intro out step
    dsimp only at step
    split at step
    · obtain ⟨written,moves,step⟩ := Result.bind_ok step
      have kept := loop (All (Positioned d)) moves prior (by
        intro result _ state before
        rw [Result.ensures_pure]
        exact All.push.mpr ⟨before,.new (.inr ⟨i,_,getElem?_pos _ _ _,rfl⟩) (by simp [Ordinary,Line.words,Vive.Source.Instruction.words])⟩)
      cases Except.ok.inj step
      exact All.push.mpr ⟨kept,.same (Array.getElem_mem _)⟩
    · cases Except.ok.inj step
      exact All.push.mpr ⟨prior,.same (Array.getElem_mem _)⟩)
  cases Except.ok.inj done
  exact ⟨⟨rfl,rfl,rfl⟩,rows⟩

end ViveProofs.Diagnostics.Signatures
