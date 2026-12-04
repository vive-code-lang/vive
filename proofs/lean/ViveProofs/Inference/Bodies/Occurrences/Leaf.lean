-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Context
import ViveProofs.Inference.Bodies.Occurrences.Operation
import ViveProofs.Inference.Bodies.Occurrences.Facts

/-! A literal records its own inferred cell. Reading a local
    writes the same type at the binding and expression
    sites associated with that occurrence. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

theorem literal : Core allowed (.literal s n) := by
  intro q i v z ctx slot ok σ m
  rw [expressionCore.eq_def] at ok
  cases i with
  | none =>
    obtain ⟨_,_,old,mark⟩ := (reads_bind ..).mp ok
    obtain ⟨rfl,seen⟩ := note mark σ
    exact ⟨_,.literal,(quiet old σ).enter seen⟩
  | some t =>
    obtain ⟨rfl,seen⟩ := note ok σ
    exact ⟨_,.literal,seen⟩

theorem boolean : Core allowed (.boolean s b) := by
  intro q i v z ctx slot ok σ m
  rw [expressionCore] at ok
  obtain ⟨r,_,old,mark⟩ := (reads_bind ..).mp ok
  have t := literal_type old (rewind mark m) ctx.ready.valid
  obtain ⟨eq,seen⟩ := note mark σ
  subst v
  have out := (quiet old σ).enter seen
  rw [t] at out
  unfold Display
  rw [t]
  exact ⟨_,.boolean,out⟩

theorem name : Core allowed (.name t) := by
  intro q i v z ctx slot ok σ m
  rw [expressionCore] at ok
  obtain ⟨l,_,find,tail⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,watch,end_⟩ := (reads_bind ..).mp tail
  split at end_
  · cases end_
  · obtain ⟨eq,seen⟩ := note end_ σ
    subst v
    exact ⟨_,.name,(lookup find σ).2.then ((quiet watch σ).enter seen)⟩

end ViveProofs.Inference.Bodies.Occurrences
