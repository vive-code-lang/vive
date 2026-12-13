-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Model

/-! An anchored iterator is a half-open interval in logical deque
    order. Its physical state carries the front bucket, capacity
    and number of surviving residents. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

structure Window where
  first : Nat
  stop : Nat
  deriving Repr, DecidableEq

namespace Window
def ty := Ty.named "DequeIter" [.word]
def left (w : Window) := w.stop-w.first
def whole (v : Ring α) : Window := ⟨0,v.len⟩
def last (w : Window) := w.stop-1
def items (w : Window) (v : Ring α) := (v.items.take w.stop).drop w.first
def token (w : Window) (v : Ring α) :=
  Value.record [.word (v.pos w.first).toUInt64,.word v.cap.toUInt64,.word w.left.toUInt64]

structure Valid (w : Window) (v : Ring α) : Prop where
  order : w.first ≤ w.stop
  bound : w.stop ≤ v.len

variable {w : Window} {v : Ring α}
theorem whole_valid (v : Ring α) : (whole v).Valid v := ⟨Nat.zero_le _,Nat.le_refl _⟩
theorem Valid.length (h : w.Valid v) : (w.items v).length = w.left := by
  have ok : w.stop ≤ v.items.length := h.bound
  simp [items,left,Nat.min_eq_left ok]

def advance (w : Window) := if w.first < w.stop then {w with first := w.first+1} else w
def retreat (w : Window) := if w.first < w.stop then {w with stop := w.stop-1} else w

theorem Valid.advance (h : w.Valid v) : w.advance.Valid v := by
  unfold Window.advance; split
  · exact ⟨by assumption,h.bound⟩
  · exact h

theorem Valid.retreat (h : w.Valid v) : w.retreat.Valid v := by
  unfold Window.retreat; split
  · refine ⟨?_,Nat.le_trans (Nat.sub_le ..) h.bound⟩
    change w.first ≤ w.stop-1; omega
  · exact h

theorem Valid.first_live (h : w.Valid v) (live : w.first < w.stop) : w.first < v.len := Nat.lt_of_lt_of_le live h.bound
theorem Valid.last_live (h : w.Valid v) (live : w.first < w.stop) : w.last < v.len := by
  have := h.bound; unfold last; omega

theorem Valid.front (h : w.Valid v) (live : w.first < w.stop) :
    w.items v = v.get w.first :: w.advance.items v := by
  have b : w.first < v.items.length := h.first_live live
  have lt : w.first < (v.items.take w.stop).length := by simp; omega
  rw [Window.advance,if_pos live]
  unfold items
  rw [List.drop_eq_getElem_cons lt]
  simp [Ring.get,b]

theorem Valid.back (h : w.Valid v) (live : w.first < w.stop) :
    w.items v = w.retreat.items v ++ [v.get w.last] := by
  have b : w.last < v.items.length := h.last_live live
  have eq : w.stop = w.last+1 := by unfold last; omega
  have small : w.first ≤ (v.items.take w.last).length := by
    rw [List.length_take]
    have := h.first_live live
    unfold last at *; omega
  have take : v.items.take w.stop = v.items.take w.last ++ [v.get w.last] := by
    rw [eq,List.take_succ_eq_append_getElem b]
    simp [Ring.get,b]
  rw [Window.retreat,if_pos live]
  unfold items
  rw [take,List.drop_append_of_le_length small]; rfl

theorem Valid.exhausted (h : w.Valid v) (end_ : w.stop ≤ w.first) :
    w.items v = [] ∧ w.advance = w ∧ w.retreat = w := by
  have len := h.length
  have z : (w.items v).length = 0 := by unfold left at len; omega
  exact ⟨List.length_eq_zero_iff.mp z,if_neg (Nat.not_lt.mpr end_),if_neg (Nat.not_lt.mpr end_)⟩
end Window

theorem Ring.Valid.step {v : Ring α} (h : v.Valid) (lt : i < v.cap) :
    Cycle.next v.cap (v.pos i) = v.pos (i+1) := by
  have inside := h.inside (by omega)
  unfold Cycle.next pos Cycle.after
  split <;> split <;> split <;> omega

theorem Ring.Valid.plus {v : Ring α} (h : v.Valid) (lt : i+d < v.cap) :
    Cycle.after v.cap (v.pos i) d = v.pos (i+d) := by
  have inside := h.inside (by omega)
  unfold pos Cycle.after
  split <;> split <;> split <;> omega

theorem Ring.Valid.minus {v : Ring α} (h : v.Valid) (nonzero : 0 < i) (lt : i < v.cap) :
    Cycle.after v.cap (v.pos i) (v.cap-1) = v.pos (i-1) := by
  have head := h.inside (by omega)
  unfold pos Cycle.after
  split <;> split <;> split <;> omega

end Vive.Core.Reference.Library.WordDeque
