-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.ExclusiveSlices
import Vive.Core.Result.Lists

/-! Exclusive slice rewrites introduce source-mapped operations at the originating access. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open ExclusiveSlices

private theorem retained (same : target.location = source.location) (shape : multiple target.words) :
    SourceRows.Follows source target :=
  .new ⟨same,by intro e; simp [e,multiple] at shape⟩

private theorem childForward (ok : ExclusiveSlices.forward fetch root target caller callee line = .ok out) :
    SourceRows.Follows line out ∧ out.grantCut = line.grantCut := by
  unfold ExclusiveSlices.forward at ok
  repeat' first
    | cases Except.ok.inj ok; exact ⟨retained rfl rfl,rfl⟩
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

theorem loweredMetadata (ok : lowerLine records scope ids edits n d spans line = .ok out) :
    SourceRows.Follows line out ∧ out.grantCut = line.grantCut := by
  unfold lowerLine lowerLine.indexed lowerLine.measured lowerLine.lowerCall at ok
  repeat' first
    | exact childForward ok
    | (cases Except.ok.inj ok; first | exact ⟨.refl _,rfl⟩ | exact ⟨retained rfl rfl,rfl⟩)
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok
    | contradiction

theorem loweredLine (ok : lowerLine records scope ids edits n d spans line = .ok out) :
    SourceRows.Follows line out := (loweredMetadata ok).1

private theorem produced {f : α → Result β} {input : Array α} {output : Array β}
    (read : input.mapM f = .ok output) (member : y ∈ output) : ∃ x ∈ input, f x = .ok y := by
  rcases input with ⟨xs⟩
  rcases output with ⟨ys⟩
  rw [List.mapM_toArray] at read
  cases h : xs.mapM f <;> simp [h,Functor.map,Except.map] at read
  subst ys
  obtain ⟨x,m,ok⟩ := Result.mapM_produced h (show y ∈ _ from by simpa using member)
  exact ⟨x,by simpa using m,ok⟩

theorem rewritten {d : Proc}
    (ran : d.body.mapM (fun l =>
      (lowerLine records scope ids edits n d spans l).mapError fun e => s!"{l.location}: {e}") = .ok lines) :
    SourceRows.All (SourceRows.Source d) lines := by
  intro row member
  obtain ⟨x,mem,ok⟩ := produced ran member
  apply (SourceRows.Source.original mem).follows
  cases h : lowerLine records scope ids edits n d spans x <;> simp [h,Except.mapError] at ok
  exact loweredLine (ok ▸ h)

end ViveProofs.Diagnostics.Signatures
