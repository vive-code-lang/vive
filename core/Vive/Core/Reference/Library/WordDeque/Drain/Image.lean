-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Cursor

/-! Each visited endpoint of the drain becomes vacant. The
    selected range, the head and surviving residents keep their
    physical positions until the drain closes. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Cursor
variable {d : Cursor α}

def gap (d : Cursor α) (i : Nat) := d.selected.first ≤ i ∧ i < d.unread.first ∨ d.unread.stop ≤ i ∧ i < d.selected.stop
instance (d : Cursor α) (i) : Decidable (gap d i) := inferInstanceAs (Decidable (_ ∨ _))
def image (d : Cursor α) : Image α := ⟨d.v.cap,d.count,fun p => if d.gap (d.v.offset p) then none else d.v.image.cell p⟩
def owner (d : Cursor α) := Value.record [d.image.storage,.word d.v.head.toUInt64,.word d.selected.first.toUInt64,
  .word d.selected.stop.toUInt64,.word d.unread.first.toUInt64,.word d.unread.stop.toUInt64]
def ty := Ty.named "DequeDrain" [.word]

theorem Valid.atIndex (h : d.Valid) (lt : i < d.v.cap) :
    d.image.cell (d.v.pos i) = if d.gap i then none else d.v.items[i]? := by simp [image,h.ring.index lt,h.ring.indexed lt]

theorem open_storage (v : Ring α) {w : Window} (valid : w.Valid v) : (create v w).image.storage = v.image.storage := by
  apply Image.congr_storage
  · rfl
  · have bound := valid.bound
    change v.len-(w.stop-w.first)+(w.stop-w.first) = v.len; omega
  · intro i _
    change (if _ then none else v.image.cell i) = _
    rw [if_neg (by simp only [gap,create]; omega)]

theorem Valid.closed (h : d.Valid) (done : ¬d.active) :
    d.image.storage = (d.v.gapAt d.selected.first d.selected.stop).storage := by
  have a := h.first
  have b := h.stop
  have c := h.order
  unfold active at done
  apply Image.congr_storage
  · rfl
  · change d.v.len-d.selected.left+(d.unread.stop-d.unread.first) = d.v.len-d.selected.left; omega
  · intro i _
    have eq : d.gap (d.v.offset i) ↔ d.selected.first ≤ d.v.offset i ∧ d.v.offset i < d.selected.stop := by
      unfold gap; omega
    simp [image,Ring.gapAt,eq]

theorem Valid.live (h : d.Valid) (ok : d.active) (s : Side) :
    d.image.cell (d.v.pos (d.pos s)) = some (d.itemAt s) := by
  have pos := h.position ok s
  have here : ¬d.gap (d.pos s) := by
    unfold active at ok
    cases s <;> simp only [gap,Cursor.pos,Window.last] <;> omega
  rw [h.atIndex (Nat.lt_of_lt_of_le pos h.ring.bound),if_neg here]
  exact Ring.get_eq pos

theorem Valid.gap_next (h : d.Valid) (ok : d.active) (s : Side) :
    (d.next s).gap i ↔ d.pos s = i ∨ d.gap i := by
  have a := h.first
  have b := h.stop
  unfold active at ok
  cases s <;> simp only [Cursor.next,gap,window,Window.advance,Window.retreat,Window.last,pos,ok,↓reduceIte] <;> omega

theorem Valid.consumed (h : d.Valid) (ok : d.active) (s : Side) :
    (d.image.take (d.v.pos (d.pos s))).storage = (d.next s).image.storage := by
  have valid := h.next s
  apply h.ring.same
  · rfl
  · rfl
  · exact (h.reduced s ok).symm
  · intro i lt
    have at_ : (d.next s).image.cell (d.v.pos i) = if (d.next s).gap i then none else d.v.items[i]? := valid.atIndex lt
    rw [h.ring.taken (Nat.lt_of_lt_of_le (h.position ok s) h.ring.bound) lt,h.atIndex lt,at_]
    simp only [h.gap_next ok s]
    by_cases e : d.pos s = i <;> simp [e]
end Cursor

end Drain

end Vive.Core.Reference.Library.WordDeque
