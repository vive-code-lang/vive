-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Model.Heap

namespace ViveProofs.Libraries.BinaryHeap

open IndexedSort

/-- Floyd's pop pushes a replacement down to a leaf before
    comparing it on the way back up. Until then both incoming
    and outgoing edges at its current position may be unordered.
    Skipping that position leaves every ancestor above its children. -/
structure Hole (o : Order α) (xs : Sequence α) (n i : Nat) : Prop where
  other : ∀ p c, p≠i → c≠i → Child p c → c<n → o.le (xs c) (xs p)
  bridge : ∀ p c, Child p i → Child i c → c<n → o.le (xs c) (xs p)

theorem Hole.descend (x : Hole o xs n i) (b : Best o xs n i j) : Hole o (swap xs i j) n j := by
  have lower := b.child.higher
  constructor
  · intro p c from_ to_ edge inside
    have lt := edge.higher
    by_cases here : p=i
    · subst p
      rw [swap_left,swap_away (by omega) to_]
      exact b.largest c edge inside
    rw [swap_away here from_]
    by_cases next : c=i
    · subst c
      rw [swap_left]
      exact x.bridge p j edge b.child b.inside
    rw [swap_away next to_]
    exact x.other p c here next edge inside
  intro p c parent child inside
  have lt := child.higher
  have same := parent.unique b.child
  subst p
  rw [swap_left,swap_away (by omega) (by omega)]
  exact x.other j c (by omega) (by omega) child inside

structure Rising (o : Order α) (xs : Sequence α) (n i : Nat) : Prop extends Hole o xs n i where
  below : ∀ c, Child i c → c<n → o.le (xs c) (xs i)

theorem Hole.leaf (x : Hole o xs n i) (stop : n/2≤i) : Rising o xs n i :=
  ⟨x,fun _ child _ => by unfold Child at child;omega⟩

theorem Rising.close (x : Rising o xs n i) (top : ∀ j, Child j i → o.le (xs i) (xs j)) : Heap o xs 0 n := by
  intro p c _ child live
  by_cases from_ : p=i
  · subst p;exact x.below _ child live
  by_cases to_ : c=i
  · subst c;exact top _ child
  exact x.other _ _ from_ to_ child live

theorem Rising.ascend (x : Rising o xs n i) (up : Child j i) (inside : i<n) (greater : o.le (xs j) (xs i)) :
    Rising o (swap xs i j) n j := by
  have upper := up.higher
  have child (c : Nat) (edge : Child j c) (lo : c<n) : o.le (swap xs i j c) (xs j) := by
    by_cases here : c=i
    · subst c;rw [swap_left];exact o.refl _
    rw [swap_away here (by have := edge.higher;omega)]
    exact x.other _ _ (by omega) here edge lo
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p c par kid edge lo
    have diff : c≠i := fun eq => par ((eq ▸ edge).unique up)
    rw [swap_away diff kid]
    by_cases here : p=i
    · subst p;rw [swap_left];exact x.bridge _ _ up edge lo
    rw [swap_away here par]
    exact x.other _ _ here diff edge lo
  · intro p c par kid live
    have lt := par.higher
    rw [swap_away (k:=p) (by omega) (by omega)]
    exact o.trans (child _ kid live) (x.other _ _ (by omega) (by omega) par (by omega))
  intro c edge lo
  rw [swap_right]
  exact o.trans (child c edge lo) greater

theorem Rising.append (ok : Heap o xs 0 i) : Rising o xs (i+1) i :=
  ⟨⟨fun p c _ ne edge low => ok p c (by omega) edge (by omega),
    fun _ _ _ child _ => by have := child.higher;omega⟩,fun _ child _ => by have := child.higher;omega⟩

end ViveProofs.Libraries.BinaryHeap
