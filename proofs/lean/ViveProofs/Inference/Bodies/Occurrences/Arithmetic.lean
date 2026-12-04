-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Dual

/-! A numerical operation records its operand demand
    and, for wrapping forms, a second demand of the
    same type. Ordered comparisons write their own
    Boolean result at the operator site. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

private theorem tail (ok : Parser.Reads (numericResult t x) q v z) (σ) :
    Wrote q z σ ((if wrapping t then demand (σ x) else skip) ++ record t.toSite (σ v)) := by
  unfold numericResult at ok
  change Wrote q z σ ((if wraps t.text then demand (σ x) else skip) ++ record t.toSite (σ v))
  by_cases h : orders t.text
  · rw [orders_plain _ h]
    simp only [h,↓reduceIte,bind_pure] at ok
    obtain ⟨_,_,a,b⟩ := (reads_bind ..).mp ok
    obtain ⟨rfl,n⟩ := note b σ
    exact (quiet a σ).then n
  · simp only [h,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
    split at ok
    · rename_i wrap
      try simp only [pure_bind] at ok
      obtain ⟨_,_,req,end_⟩ := (reads_bind ..).mp ok
      obtain ⟨rfl,n⟩ := note end_ σ
      rw [if_pos wrap]
      exact (require req σ).then n
    · rename_i wrap
      obtain ⟨rfl,n⟩ := note ok σ
      rw [if_neg wrap,skip_left]
      exact n

@[local infer_steps] theorem preserved (t x) : Persistence.Preserving (numericResult t x) := by
  unfold numericResult
  retains_types

private theorem pair_writes (plain : logic t = false) : SelectedPair t (numericPair t) := by
  intro q x y v z ctx hi hj ok σ m
  obtain ⟨⟨⟩,_,join,more⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,need,write⟩ := (reads_bind ..).mp more
  have prior := rewind need (rewind write m)
  refine ⟨rewind join prior,unified ctx hi hj join prior,?_⟩
  have r := (quiet join σ).enter ((require need σ).then (tail write σ))
  unfold binaryTail
  simp only [plain,Bool.false_eq_true,↓reduceIte,assoc]
  exact r

theorem numeric (op : NumericOperator t.text) (l : Reader allowed a) (r : Reader allowed b) :
    Core allowed (.binary t a b) := by
  intro q i v z ctx slot ok
  rw [unseeded,generated_pair _ _ _ op] at ok
  have plain : logic t = false := Bool.eq_false_iff.mpr (fun h => Predicates.only (.inl h) op)
  exact paired (pair_writes plain) plain l r ctx ok

end ViveProofs.Inference.Bodies.Occurrences
