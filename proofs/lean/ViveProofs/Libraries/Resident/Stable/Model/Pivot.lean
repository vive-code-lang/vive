-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Facing

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

def Below (ord : Order α) (strict : Bool) (x y : α) := ord.le x y ∧ (strict = true → ¬ord.le y x)

theorem Below.before (a : ord.le x y) (b : Below ord strict y z) : Below ord strict x z :=
  ⟨ord.trans a b.1,fun flag rev => b.2 flag (ord.trans rev a)⟩

theorem Below.after (a : Below ord strict x y) (b : ord.le y z) : Below ord strict x z :=
  ⟨ord.trans a.1 b,fun flag rev => a.2 flag (ord.trans b rev)⟩

/-- An upper bound keeps ties before the cut. A lower bound keeps
    ties after the cut. The interval between l and r is unclassified. -/
structure Search (ord : Order α) (xs : Sequence α) (pivot : α) (upper : Bool) (lo hi l r : Nat) : Prop where
  low : lo ≤ l
  span : l ≤ r
  high : r ≤ hi
  before : ∀ i, Within lo l i → Below ord (!upper) (xs i) pivot
  after : ∀ i, Within r hi i → Below ord upper pivot (xs i)

abbrev Cut (ord : Order α) (xs : Sequence α) (pivot : α) (upper : Bool) (lo hi cut : Nat) :=
  Search ord xs pivot upper lo hi cut cut

namespace Search

theorem start (h : lo ≤ hi) : Search ord xs pivot upper lo hi lo hi :=
  ⟨Nat.le_refl _,h,Nat.le_refl _,by intro i hit; unfold Within at hit; omega,by intro i hit; unfold Within at hit; omega⟩

variable {α : Type} {ord : Order α} {xs : Sequence α} {pivot : α} {upper : Bool} {lo hi l r k : Nat}
  (h : Search ord xs pivot upper lo hi l r) (sorted : OrderedRange ord lo hi xs) (hit : Within l r k)

include h sorted hit in
theorem left (part : Below ord (!upper) (xs k) pivot) : Search ord xs pivot upper lo hi (k+1) r := by
  have low := h.low
  have high := h.high
  unfold Within at hit
  refine ⟨by omega,by omega,high,?_,h.after⟩
  intro i pos
  unfold Within at pos
  exact Below.before (sorted i k (by omega) (by omega) (by omega)) part

include h sorted hit in
theorem right (part : Below ord upper pivot (xs k)) : Search ord xs pivot upper lo hi l k := by
  have low := h.low
  have high := h.high
  unfold Within at hit
  refine ⟨low,by omega,by omega,h.before,?_⟩
  intro i pos
  unfold Within at pos
  exact part.after (sorted k i (by omega) (by omega) (by omega))

end Search

/-- Two cuts split the merge. The inner two pieces cross strictly;
    the outer two are ordered across the new split. -/
structure SplitAt (ord : Order α) (xs : Sequence α) (lo mid hi a b : Nat) : Prop where
  left : lo ≤ a
  before : a ≤ mid
  after : mid ≤ b
  right : b ≤ hi
  lower : lo < boundary a mid b
  upper : boundary a mid b < hi
  inner : Crossed ord xs a mid b
  outer : ∀ i, Within lo a i → ∀ j, Within b hi j → ord.le (xs i) (xs j)

namespace SplitAt

theorem leftPivot (s : Facing ord xs lo mid hi) (p : lo < a) (q : a < mid)
    (cut : Cut ord xs (xs a) false mid hi b) : SplitAt ord xs lo mid hi a b := by
  have m := cut.low
  have high := cut.high
  refine ⟨by omega,by omega,m,high,by unfold boundary; omega,by unfold boundary; omega,?_,?_⟩
  · intro x u y v
    have cmp := (cut.before y v).after (s.left a x (by omega) u.1 u.2)
    exact ⟨cmp.1,cmp.2 rfl⟩
  · intro i u j v
    exact ord.trans (s.left i a u.1 (Nat.le_of_lt u.2) q) (cut.after j v).1

theorem rightPivot (s : Facing ord xs lo mid hi) (p : mid < b) (q : b < hi)
    (cut : Cut ord xs (xs b) true lo mid a) : SplitAt ord xs lo mid hi a b := by
  have m := cut.low
  have high := cut.high
  refine ⟨m,high,by omega,by omega,by unfold boundary; omega,by unfold boundary; omega,?_,?_⟩
  · intro x u y v
    have cmp := Below.before (s.right y b v.1 (Nat.le_of_lt v.2) q) (cut.after x u)
    exact ⟨cmp.1,cmp.2 rfl⟩
  · intro i u j v
    exact ord.trans (cut.before i u).1 (s.right b j (by omega) v.1 v.2)

end SplitAt

end ViveProofs.Libraries.Resident.Stable
