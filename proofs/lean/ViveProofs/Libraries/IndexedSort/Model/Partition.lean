-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.IndexedSort

section

/-- The two unsorted sides of a partition are separated by elements
    equivalent to its pivot. The middle interval contains the pivot. -/
structure Split (o : Order α) (pivot : α) (lo l r hi : Nat) (xs : Sequence α) : Prop where
  start : lo ≤ l
  middle : l < r
  stop : r ≤ hi
  below : ∀ i, lo ≤ i → i < r → o.le (xs i) pivot
  above : ∀ i, l ≤ i → i < hi → o.le pivot (xs i)

variable {o : Order α} {xs ys zs : Sequence α} {pivot : α}

theorem Split.sorted (h : Split o pivot lo l r hi xs) (left : OrderedRange o lo l xs)
    (right : OrderedRange o r hi xs) : OrderedRange o lo hi xs := by
  intro i j low le high
  by_cases early : j < l
  · exact left i j low le early
  by_cases late : r ≤ i
  · exact right i j late le high
  exact o.trans (h.below i low (by omega)) (h.above j (by omega) high)

theorem Split.left (h : Split o pivot lo l r hi xs) (e : Edits lo l xs ys) : Split o pivot lo l r hi ys := by
  have gap := h.middle
  refine ⟨h.start,h.middle,h.stop,?_,?_⟩
  · intro i low high
    by_cases inside : i < l
    · exact e.every (o.le · pivot) (fun j hj => h.below j hj.1 (Nat.lt_trans hj.2 gap)) i ⟨low,inside⟩
    rw [e.outside (fun hit => inside hit.2)]
    exact h.below i low high
  · intro i low high
    rw [e.outside (by unfold Within; omega)]
    exact h.above i low high

theorem Split.right (h : Split o pivot lo l r hi xs) (e : Edits r hi xs ys) : Split o pivot lo l r hi ys := by
  have gap := h.middle
  refine ⟨h.start,h.middle,h.stop,?_,?_⟩
  · intro i low high
    rw [e.outside (by unfold Within; omega)]
    exact h.below i low high
  · intro i low high
    by_cases inside : r ≤ i
    · exact e.every (o.le pivot) (fun j hj => h.above j (Nat.le_trans (Nat.le_of_lt gap) hj.1) hj.2) i ⟨inside,high⟩
    rw [e.outside (fun hit => inside hit.1)]
    exact h.above i low high

theorem OrderedRange.other (h : OrderedRange o lo hi xs) (e : Edits a b xs ys) (disjoint : b ≤ lo ∨ hi ≤ a) :
    OrderedRange o lo hi ys := by
  intro i j low le high
  rw [e.outside (k := i) (by unfold Within; omega),e.outside (k := j) (by unfold Within; omega)]
  exact h i j low le high

theorem Split.leftFirst (h : Split o pivot lo l r hi xs) (first : ResultRange o lo l xs true ys)
    (second : ResultRange o r hi ys ok zs) : ResultRange o lo hi xs ok zs := by
  have start := h.start
  have gap := h.middle
  have stop := h.stop
  refine ⟨(first.edits.extend (by omega) (by omega)).trans (second.edits.extend (by omega) (by omega)),?_⟩
  intro tag
  exact ((h.left first.edits).right second.edits).sorted ((first.sorted rfl).other second.edits (by omega)) (second.sorted tag)

theorem Split.rightFirst (h : Split o pivot lo l r hi xs) (first : ResultRange o r hi xs true ys)
    (second : ResultRange o lo l ys ok zs) : ResultRange o lo hi xs ok zs := by
  have start := h.start
  have gap := h.middle
  have stop := h.stop
  refine ⟨(first.edits.extend (by omega) (by omega)).trans (second.edits.extend (by omega) (by omega)),?_⟩
  intro tag
  exact ((h.right first.edits).left second.edits).sorted (second.sorted tag) ((first.sorted rfl).other second.edits (by omega))

end

section

/-- During a partition the pivot occupies the last slot. In the visited
    prefix [lo,scan), [lo,l) is below the pivot, [l,r) is equivalent
    to it and [r,scan) is above it. -/
structure Front (o : Order α) (pivot : α) (lo l r scan last : Nat) (xs : Sequence α) : Prop where
  start : lo ≤ l
  gap : l ≤ r
  seen : r ≤ scan
  limit : scan ≤ last
  atLast : xs last = pivot
  below : ∀ i, lo ≤ i → i < r → o.le (xs i) pivot
  above : ∀ i, l ≤ i → i < scan → o.le pivot (xs i)

variable {o : Order α} {xs : Sequence α} {pivot : α}

theorem Front.empty (size : lo ≤ last) : Front o (xs last) lo lo lo lo last xs :=
  ⟨by omega,by omega,by omega,size,rfl,by intro _ _ _; omega,by intro _ _ _; omega⟩

theorem Front.high (h : Front o pivot lo l r k last xs) (next : k < last) (ge : o.le pivot (xs k)) :
    Front o pivot lo l r (k+1) last xs := by
  refine ⟨h.start,h.gap,Nat.le.step h.seen,by omega,h.atLast,h.below,?_⟩
  intro i a b
  by_cases same : i = k
  · subst i; exact ge
  exact h.above i a (by omega)

theorem Front.highSwap (h : Front o pivot lo l l k last xs) (next : k < last) (ge : o.le pivot (xs k)) :
    Front o pivot lo l l (k+1) last (swap xs l k) := by
  have seen := h.seen
  have grown := h.high next ge
  refine ⟨h.start,h.gap,grown.seen,grown.limit,?_,?_,?_⟩
  · rw [swap_away (by omega) (by omega),h.atLast]
  · intro i a b
    rw [swap_away (by omega) (by omega)]
    exact h.below i a b
  · intro i a b
    have edits : Edits l (k+1) xs (swap xs l k) := .one ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    exact edits.every (o.le pivot) (fun j r => grown.above j r.1 r.2) i ⟨a,b⟩

/-- Swapping the current key into the end of the equal group moves
    the displaced upper key to the cursor. -/
private theorem lower (h : Front o pivot lo l r k last xs) (le : o.le (xs k) pivot)
    (a : lo ≤ i) (b : i < r+1) : o.le (swap xs r k i) pivot := by
  have seen := h.seen
  by_cases eq : i = r
  · subst i; simpa using le
  rw [swap_away eq (by omega)]
  exact h.below i a (by omega)

private theorem upper (h : Front o pivot lo l r k last xs) (a : l ≤ i) (b : i < k+1)
    (out : i ≠ r) : o.le pivot (swap xs r k i) := by
  have seen := h.seen
  by_cases cursor : i = k
  · subst i; rw [swap_right]; exact h.above _ h.gap (by omega)
  rw [swap_away out cursor]
  exact h.above i a (by omega)

theorem Front.middle (h : Front o pivot lo l r k last xs) (next : k < last)
    (le : o.le (xs k) pivot) (ge : o.le pivot (xs k)) :
    Front o pivot lo l (r+1) (k+1) last (swap xs r k) := by
  have seen := h.seen
  refine ⟨h.start,h.gap.step,by omega,by omega,?_,fun _ a b => lower h le a b,?_⟩
  · rw [swap_away (by omega) (by omega),h.atLast]
  · intro i a b
    by_cases eq : i = r
    · subst i; simpa using ge
    exact upper h a b eq

theorem Front.low (h : Front o pivot lo l r k last xs) (next : k < last)
    (le : o.le (xs k) pivot) :
    Front o pivot lo (l+1) (r+1) (k+1) last (swap (swap xs r k) l r) := by
  have seen := h.seen
  have start := h.start
  have gap := h.gap
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [swap_away (by omega) (by omega),swap_away (by omega) (by omega),h.atLast]
  · intro i a b
    have both : Edits lo (r+1) (swap xs r k) (swap (swap xs r k) l r) := .one ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    exact both.every (o.le · pivot) (fun j inside => lower h le inside.1 inside.2) i ⟨a,b⟩
  · intro i a b
    by_cases eq : i = r
    · subst i; rw [swap_right]; exact upper h (by omega) (by omega) (by omega)
    rw [swap_away (by omega) eq]
    exact upper h (by omega) b eq

@[simp] theorem swap_self (xs : Sequence α) (i : Nat) : swap xs i i = xs := by
  funext k
  by_cases same : k = i
  · subst k; simp
  exact swap_away same same

theorem Front.lowSwap (h : Front o pivot lo l l k last xs) (next : k < last)
    (le : o.le (xs k) pivot) :
    Front o pivot lo (l+1) (l+1) (k+1) last (swap xs l k) := by
  simpa only [swap_self] using h.low next le

theorem Front.finish (h : Front o pivot lo l r last last xs) :
    Split o pivot lo l (r+1) (last+1) (swap xs r last) := by
  have gap := h.gap
  have seen := h.seen
  have eq : o.le (xs last) pivot := by rw [h.atLast]; exact o.refl pivot
  refine ⟨h.start,by omega,by omega,fun _ a b => lower h eq a b,?_⟩
  intro i a b
  by_cases same : i = r
  · subst i; rw [swap_left,h.atLast]; exact o.refl pivot
  exact upper h a b same

end

end ViveProofs.Libraries.IndexedSort
