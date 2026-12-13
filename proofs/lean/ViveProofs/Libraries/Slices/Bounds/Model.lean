-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import Vive.Core.Reference.Library.Search.Kernel

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace Bounds

abbrev Side := Library.Search.Side

def earlier (side : Side) (o : Order α) (x needle : α) :=
  match side with
  | .lower => ¬o.le needle x
  | .upper => o.le x needle

theorem earlier_iff (cmp : Rank o x needle r) :
    earlier side o x needle ↔ r < side.limit := by
  have left := cmp.left
  have right := cmp.right
  cases side <;> simp only [earlier,Library.Search.Side.limit,←left,←right] <;>
    rcases cmp.values with e|e|e <;> subst r <;> decide

def Initial (test : Nat → Prop) (n : Nat) := ∀ i j, i ≤ j → j < n → test j → test i

theorem initial {xs : Sequence α} (side : Side) (sorted : Sorted o xs n) (needle : α) :
    Initial (fun i => earlier side o (xs i) needle) n := by
  intro i j le hit h
  cases side with
  | lower => exact fun hi => h (o.trans hi (sorted i j le hit))
  | upper => exact o.trans (sorted i j le hit) h

/-- The returned index is always in bounds or immediately after the
    last element. If the predicate holds on an initial segment, this
    index identifies that segment exactly. -/
structure Boundary (test : Nat → Prop) (n pos : Nat) : Prop where
  limit : pos ≤ n
  exact_ : Initial test n → ∀ i, i < n → (i < pos ↔ test i)

abbrev Answer (side : Side) (key : StructuralKeys.Plan) (v : View) (needle : Value) :=
  Boundary (fun i => earlier side key.order (v.read i) needle) v.n

theorem Answer.partition (answer : Answer side key v needle pos) (ordered : Sorted key.order v.read v.n)
    (i : Nat) (low : i < v.n) : i < pos ↔ earlier side key.order (v.read i) needle :=
  answer.exact_ (initial side ordered needle) i low

/-- The match bit tests the key at the lower bound, in logical order. -/
structure Match (k : StructuralKeys.Plan) (read : Sequence Value) (n : Nat) (x : Value)
    (pos : Nat) (found : Bool) : Prop where
  bound : Boundary (fun i => earlier .lower k.order (read i) x) n pos
  tested : found = true ↔ pos < n ∧ k.same (read pos) x

theorem Match.first (h : Match k xs n x pos found) (sorted : Sorted k.order xs n)
    (i : Nat) (low : i < n) (same : k.same (xs i) x) : pos ≤ i := by
  have before := h.bound.exact_ (initial .lower sorted x) i low
  have tie := (k.tied _ _).mp same
  exact Nat.le_of_not_gt (fun lt => before.mp lt tie.2)

theorem Match.member_iff (h : Match k xs n x pos found) (sorted : Sorted k.order xs n) :
    found = true ↔ ∃ i, i < n ∧ k.same (xs i) x := by
  constructor
  · exact fun hit => ⟨pos,h.tested.mp hit⟩
  · rintro ⟨i,low,same⟩
    have le := h.first sorted i low same
    have inside := Nat.lt_of_le_of_lt le low
    have before := h.bound.exact_ (initial .lower sorted x) pos inside
    have tie := (k.tied _ _).mp same
    have right : k.order.le x (xs pos) := Classical.byContradiction fun no => Nat.lt_irrefl _ (before.mpr no)
    exact h.tested.mpr ⟨inside,(k.tied _ _).mpr ⟨k.order.trans (sorted pos i le low) tie.1,right⟩⟩

structure Cursor (test : Nat → Prop) (n first rem : Nat) : Prop where
  bound : first+rem ≤ n
  left : Initial test n → ∀ i, i < first → test i
  right : Initial test n → ∀ i, first+rem ≤ i → i < n → ¬test i

namespace Cursor

theorem begin_ : Cursor test n 0 n := ⟨by omega,by omega,by omega⟩

variable {test : Nat → Prop} (c : Cursor test n first rem)

theorem done (c : Cursor test n pos 0) : Boundary test n pos :=
  ⟨c.bound,fun asc i hi => ⟨fun low => c.left asc i low,fun yes =>
    Nat.lt_of_not_ge (fun high => c.right asc i high hi yes)⟩⟩

include c in
theorem accept (inside : k < rem) (yes : test (first+k)) (step : j ≤ k+1) (small : j ≤ rem) :
    Cursor test n (first+j) (rem-j) := by
  have fits := c.bound
  exact ⟨by omega,fun asc i low => asc i (first+k) (by omega) (by omega) yes,
    fun asc i high => c.right asc i (by omega)⟩

include c in
theorem reject (no : ¬test (first+k)) (keep : k ≤ j) (small : j ≤ rem) : Cursor test n first j := by
  have fits := c.bound
  exact ⟨by omega,c.left,fun asc i high hit ok => no (asc (first+k) i (by omega) hit ok)⟩

end Cursor

end Bounds

end ViveProofs.Libraries.Slices
