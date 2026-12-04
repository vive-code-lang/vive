-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Leaf

/-! A unary operator writes its operand's type at the
    operator site. Negation also records the operand
    type for its numeric or signed requirement. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

theorem needed {kind : Restriction} (read : Parser.Reads (Elaboration.require (kind.test site i)) q r z) (σ) : Wrote q z σ (demand (σ i)) := by
  cases kind <;> exact require read σ

private theorem preserves (t e i) : Persistence.Preserving (unaryAction t e i) := by
  unfold unaryAction
  retains_types

private theorem tail (ok : Parser.Reads (unaryAction t e i) q j z) (σ) : j = i ∧ Wrote q z σ (unaryTail t (σ i)) := by
  unfold unaryAction at ok
  unfold unaryTail
  by_cases h : t.text = "!"
  · simp only [h,beq_self_eq_true,↓reduceIte] at ok ⊢
    obtain ⟨_,_,op,end_⟩ := (reads_bind ..).mp ok
    obtain ⟨eq,n⟩ := note end_ σ
    exact ⟨eq,(quiet op σ).then n⟩
  · simp only [beq_iff_eq,h,↓reduceIte] at ok ⊢
    obtain ⟨_,_,op,end_⟩ := (reads_bind ..).mp ok
    obtain ⟨eq,n⟩ := note end_ σ
    exact ⟨eq,(needed op σ).then n⟩

theorem unary (inner : Reader allowed e) : Core allowed (.unary t e) := by
  intro q i v z ctx slot ok σ m
  have same : expressionCore (.unary t e) i = expression (.unary t e) := by
    rw [expression_none,expressionCore.eq_def,expressionCore.eq_def]
  rw [same,unary_equation] at ok
  obtain ⟨_,_,read,end_⟩ := (reads_bind ..).mp ok
  obtain ⟨rfl,w⟩ := tail end_ σ
  obtain ⟨_,p,out⟩ := (inner.free ctx read).paints σ (rewind end_ m (preserves ..))
  exact ⟨_,.unary p,out.then w⟩

end ViveProofs.Inference.Bodies.Occurrences
