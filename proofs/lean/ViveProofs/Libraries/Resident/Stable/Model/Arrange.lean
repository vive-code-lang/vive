-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Pivot
import ViveProofs.Libraries.IndexedSort.Model.Partition

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- After a rotation, the two independent merges meet at a boundary
    across which all keys already agree with the final order. -/
structure Blocks (ord : Order α) (xs : Sequence α) (lo a cut b hi : Nat) : Prop where
  one : Facing ord xs lo a cut
  two : Facing ord xs cut b hi
  bridge : Bridges ord xs lo cut hi

namespace SplitAt

variable {ord : Order α} {xs : Sequence α} {lo mid hi a b : Nat} (s : Facing ord xs lo mid hi)
  (p : SplitAt ord xs lo mid hi a b)

include s p in
theorem parts : Blocks ord (xs ∘ rotate a mid b) lo a (boundary a mid b) b hi := by
  let f := rotate a mid b
  let cut := boundary a mid b
  have lower := p.left
  have upper := p.right
  have m := p.before
  have n := p.after
  have l : a ≤ cut := by unfold cut boundary; omega
  have r : cut ≤ b := by unfold cut boundary; omega
  have first {i} (h : i < a) : f i = i := Rotate.outside (by unfold Within; omega)
  have last {i} (h : b ≤ i) : f i = i := Rotate.outside (by unfold Within; omega)
  have begin_ {i} (h : a ≤ i) (g : i < cut) : f i = i+(mid-a) ∧ Within mid b (f i) :=
    Rotate.first m n ⟨h,g⟩
  have end_ {i} (h : cut ≤ i) (g : i < b) : f i = i-(b-mid) ∧ Within a mid (f i) :=
    Rotate.second m n ⟨h,g⟩
  change Blocks ord (xs ∘ f) lo a cut b hi
  refine ⟨⟨lower,l,?_,?_⟩,⟨r,upper,?_,?_⟩,?_⟩
  · intro i j x y z
    simp only [Function.comp_apply,first (i := i) (by omega),first z]
    exact s.left i j x y (by omega)
  · intro i j x y z
    obtain ⟨e,lo_,hi_⟩ := begin_ x (by omega)
    obtain ⟨g,u,v⟩ := begin_ (i := j) (by omega) z
    exact s.right (f i) (f j) lo_ (by omega) (by omega)
  · intro i j x y z
    obtain ⟨e,lo_,hi_⟩ := end_ x (by omega)
    obtain ⟨g,u,v⟩ := end_ (i := j) (by omega) z
    exact s.left (f i) (f j) (by omega) (by omega) v
  · intro i j x y z
    simp only [Function.comp_apply,last x,last (i := j) (by omega)]
    exact s.right i j (by omega) y z
  · intro i x j y
    obtain ⟨v,u⟩ := x
    obtain ⟨v',u'⟩ := y
    change ord.le (xs (f i)) (xs (f j))
    by_cases left : i < a <;> by_cases right : b ≤ j
    · rw [first left,last right]; exact p.outer _ ⟨v,left⟩ _ ⟨right,u'⟩
    · have ⟨x,y⟩ := (end_ v' (by omega)).2
      rw [first left]; exact s.left i (f j) v (by omega) y
    · have ⟨x,y⟩ := (begin_ (i := i) (by omega) u).2
      rw [last right]; exact s.right (f i) j x (by omega) u'
    · exact (p.inner _ (end_ v' (by omega)).2 _ (begin_ (by omega) u).2).1

end SplitAt

theorem Blocks.next (h : Blocks ord xs lo a cut b hi) (first : Motion ord lo cut xs ys) :
    Facing ord ys cut b hi :=
  ⟨h.two.lower,h.two.upper,h.two.left.other first.edits (.inl (Nat.le_refl _)),h.two.right.other first.edits (.inl h.two.lower)⟩

theorem Blocks.collect (h : Blocks ord xs lo a cut b hi) (first : Motion ord lo cut xs ys) (second : Motion ord cut hi ys zs)
    (left : OrderedRange ord lo cut ys) (right : OrderedRange ord cut hi zs) : OrderedRange ord lo hi zs := by
  have pair : Facing ord zs lo cut hi := ⟨Nat.le_trans h.one.lower h.one.upper,Nat.le_trans h.two.lower h.two.upper,
    left.other second.edits (.inr (Nat.le_refl _)),right⟩
  exact pair.join ((h.bridge.first first).last second)

end ViveProofs.Libraries.Resident.Stable
