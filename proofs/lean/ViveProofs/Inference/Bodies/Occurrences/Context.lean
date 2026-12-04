-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Input
import ViveProofs.Inference.Bodies.Occurrences.Quiet

/-! Contextual inference can compress and unify cells
    before and after the core reader. The core value
    retains its occurrence annotations in the final model. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open scoped Persistence

theorem quiet {act : Solve α} (read : Parser.Reads act q x z) (σ) (h : Silent act := by silence) : Wrote q z σ skip :=
  h.success read σ

theorem rewind {act : Solve α} (read : Parser.Reads act q x z) (m : Model z.store σ)
    (h : Persistence.Preserving act := by retains_types) : Model q.store σ := (h.success read).store σ m

theorem compressed (eq : z = {q with store := z.store}) : Quiet q z := by
  rw [eq]
  exact Quiet.fixed rfl rfl rfl rfl

private theorem last {q : Problem} (r : Ready q) (h : Parser.Reads (joinExpected e i v) q x z)
    (m : Model z.store σ) : x = v ∧ Model q.store σ ∧ Wrote q z σ skip := by
  obtain ⟨t,g,_,eq,run⟩ := finish_value r e i v
  unfold Parser.Reads at h
  rw [run] at h
  obtain ⟨_,_,u,f⟩ := (Parser.reads_bind ..).mp h
  cases f
  exact ⟨rfl,g.preserves σ (rewind u m),(compressed eq σ).enter (quiet u σ)⟩

theorem Core.reader (h : Core plan e) (form : Term plan.allowed e) : Reader plan e := by
  intro q i v z start b ok
  refine packaging form start b ok ?_
  cases i with
  | none =>
    rw [expression_none] at ok
    exact h start b ok
  | some k =>
    obtain ⟨t,g,_,eq,run⟩ := enter_value start.ready e k
    unfold Parser.Reads at ok
    rw [run] at ok
    obtain ⟨x,mid,read,end_⟩ := (Parser.reads_bind ..).mp ok
    have base := start.after (Conversions.erased g)
    have sized := Nat.lt_of_lt_of_le (b k rfl) g.size
    have model := (Conversions.reads form).seed t k base sized
    unfold Parser.Reads at read
    rw [read] at model
    obtain ⟨_,_,built⟩ := model
    intro σ m
    obtain ⟨rfl,joint,suffix⟩ := last built.move.ready end_ m
    obtain ⟨piece,visible,keys⟩ := h base (by simpa [Slot]) read σ joint
    rw [table_eq g.same.signatures] at visible
    exact ⟨piece,visible,((compressed eq σ).enter keys).leave suffix⟩

end ViveProofs.Inference.Bodies.Occurrences
