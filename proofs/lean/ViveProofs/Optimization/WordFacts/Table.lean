-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Decisions

namespace ViveProofs.Optimization.WordFacts
open Vive.Core SSA SSA.WordFacts

def Tagged (c : Context) (pc : Nat) (take : Bool) :=
  ∃ cmp a b i j, (c.p.graph.sites[pc]?).map Site.instruction = some (.step (.cmp cmp a b) i j) ∧
    Decides c pc cmp a b (some take)

def Table (c : Context) (entries : Std.HashMap Nat Bool) :=
  ∀ (pc : Nat) answer, entries[pc]? = some answer → Tagged c pc answer

theorem Table.put (h : Table c t) (entry : Tagged c pc take) : Table c (t.insert pc take) := by
  intro i answer hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i same
    cases beq_iff_eq.mp same
    cases hit
    exact entry
  · exact h _ _ hit

private def retained (q : β → Prop) : ForInStep β → Prop
  | .done s | .yield s => q s

private theorem iterate (xs : List α) (start : β) (f : (a : α) → a ∈ xs → β → StateM σ (ForInStep β))
    (valid : q start) (step_ : ∀ x mem s, q s → Ensures p (retained q) (f x mem s)) :
    Ensures p q (forIn' xs start f) := by
  induction xs generalizing start with
  | nil => rw [List.forIn'_nil]; exact Ensures.pure_ valid
  | cons a as recurse =>
    rw [List.forIn'_cons]
    apply (step_ _ _ _ valid).then_
    intro move next
    cases move with
    | done => exact Ensures.pure_ next
    | yield s => exact recurse s _ next (fun x mem => step_ x (.tail _ mem))

theorem decisions_sound (c : Context) : Ensures (Accurate c) (Table c) (decisions c) := by
  unfold decisions
  dsimp only
  rw [bind_pure,Std.Range.forIn'_eq_forIn'_range']
  apply iterate
  · simp [Table]
  intro pc mem seen valid
  dsimp only
  split
  · rename_i cmp a b y n ins
    apply (comparisonAt_sound c pc cmp a b).then_
    intro answer justified
    cases answer with
    | none => exact Ensures.pure_ valid
    | some take =>
      apply Ensures.pure_
      apply valid.put
      refine ⟨cmp,a,b,y,n,?_,justified⟩
      rw [Array.getElem?_eq_getElem]
      exact congrArg some ins
  · exact Ensures.pure_ valid

end ViveProofs.Optimization.WordFacts
