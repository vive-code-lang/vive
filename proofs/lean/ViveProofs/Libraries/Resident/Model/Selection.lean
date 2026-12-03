-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Model.Partition

namespace ViveProofs.Libraries.Resident

open IndexedSort

/-- Rank condition on a half-open range. Ties may appear on either side
    of the selected resident. -/
structure AtRank (o : Order α) (xs : Sequence α) (lo pos hi : Nat) : Prop where
  inside : Within lo hi pos
  lower : ∀ i, lo ≤ i → i < pos → o.le (xs i) (xs pos)
  upper : ∀ i, pos < i → i < hi → o.le (xs pos) (xs i)

theorem AtRank.sorted (inside : Within lo hi pos) (done : OrderedRange o lo hi xs) : AtRank o xs lo pos hi :=
  ⟨inside,fun i a b => done i pos a (Nat.le_of_lt b) inside.2,
    fun i a b => done pos i inside.1 (Nat.le_of_lt a) b⟩

namespace AtRank
variable {o : Order α} (p : Split o pivot lo l r hi xs)
include p

theorem middle (at_ : Within l r k) : AtRank o xs lo k hi := by
  obtain ⟨a,b⟩ := at_
  have first := p.start
  have last := p.stop
  refine ⟨⟨by omega,by omega⟩,?_,?_⟩
  · intro i c d
    exact o.trans (p.below i c (by omega)) (p.above k a (by omega))
  · intro i c d
    exact o.trans (p.below k (by omega) b) (p.above i (by omega) d)

theorem left (h : AtRank o xs lo k l) : AtRank o xs lo k hi := by
  obtain ⟨a,b⟩ := h.inside
  have mid := p.middle
  have last := p.stop
  refine ⟨⟨a,by omega⟩,h.lower,?_⟩
  intro i c d
  by_cases early : i < l
  · exact h.upper i c early
  · exact o.trans (p.below k a (by omega)) (p.above i (by omega) d)

theorem right (h : AtRank o xs r k hi) : AtRank o xs lo k hi := by
  obtain ⟨a,b⟩ := h.inside
  have mid := p.middle
  have begin_ := p.start
  refine ⟨⟨by omega,b⟩,?_,h.upper⟩
  intro i c d
  by_cases early : i < r
  · exact o.trans (p.below i c early) (p.above k (by omega) b)
  · exact h.lower i (by omega) d

end AtRank

structure Selection (o : Order α) (xs : Sequence α) (lo pos hi : Nat) (ok : Bool) (ys : Sequence α) : Prop where
  edits : Edits lo hi xs ys
  ranked : ok = true → AtRank o ys lo pos hi

namespace Selection
theorem refused (edits : Edits lo hi xs ys) : Selection o xs lo k hi false ys := ⟨edits,by simp⟩

theorem before (h : Selection o ys lo k hi ok zs) (edits : Edits lo hi xs ys) : Selection o xs lo k hi ok zs :=
  ⟨edits.trans h.edits,h.ranked⟩

theorem sorted (inside : Within lo hi k) (h : ResultRange o lo hi xs ok ys) : Selection o xs lo k hi ok ys :=
  ⟨h.edits,fun b => AtRank.sorted inside (h.sorted b)⟩

theorem left (p : Split o pivot lo l r hi xs) (h : Selection o xs lo k l ok ys) : Selection o xs lo k hi ok ys := by
  have mid := p.middle
  have last := p.stop
  exact ⟨h.edits.extend (by omega) (by omega),fun ok => AtRank.left (p.left h.edits) (h.ranked ok)⟩

theorem right (p : Split o pivot lo l r hi xs) (h : Selection o xs r k hi ok ys) : Selection o xs lo k hi ok ys := by
  have mid := p.middle
  have first := p.start
  exact ⟨h.edits.extend (by omega) (by omega),fun ok => AtRank.right (p.right h.edits) (h.ranked ok)⟩

end Selection

end ViveProofs.Libraries.Resident
