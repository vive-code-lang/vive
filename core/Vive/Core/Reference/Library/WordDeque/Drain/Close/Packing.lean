-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Model
import Vive.Core.Reference.Library.WordDeque.Hole.Width

/-! The exhausted backing is precisely the survivors with a
    vacant run inserted after the retained prefix. Its width
    equals the length of the original selected range. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Cursor
variable {d : Cursor α}

private theorem survivor (h : d.Valid) (i) :
    d.survivors[i]? = if i<d.selected.first then d.v.items[i]? else d.v.items[i+d.width]? := by
  have size : d.selected.first ≤ d.v.items.length := Nat.le_trans h.selected.order h.bound
  rw [survivors,List.getElem?_append,List.length_take,Nat.min_eq_left size]
  by_cases left : i < d.selected.first
  · simp [left]
  · have span := h.span
    simp [left,show d.selected.stop+(i-d.selected.first)=i+d.width by omega]

theorem Valid.packed (h : d.Valid) (empty : ¬d.active) :
    d.image.storage = (d.base.spread d.width d.selected.first).storage := by
  rw [h.closed empty]
  apply h.ring.same
  · rfl
  · rfl
  · exact h.length.symm
  · intro i lt
    have w := h.span
    rw [h.ring.gap_at _ _ lt]
    change _ = (d.base.spread d.width d.selected.first).cell (d.base.pos i)
    rw [h.base.spread_read _ _ lt,Ring.spaced]
    change _ = (if i < d.selected.first then d.survivors[i]? else
      if i < d.selected.first+d.width then none else d.survivors[i-d.width]?)
    rw [survivor h,survivor h,w]
    by_cases before : i < d.selected.first
    · simp [before,Nat.not_le.mpr before]
    by_cases gap_ : i < d.selected.stop
    · simp [before,Nat.le_of_not_gt before,gap_]
    · simp [before,gap_,show ¬i-d.width < d.selected.first by omega,show i-d.width+d.width = i by omega]

end Cursor

end Drain

end Vive.Core.Reference.Library.WordDeque
