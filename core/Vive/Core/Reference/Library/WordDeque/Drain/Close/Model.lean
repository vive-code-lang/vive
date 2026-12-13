-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Image
import Vive.Core.Reference.Library.WordDeque.Arithmetic
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! After exhaustion the survivors form one logical ring with a
    vacancy between the prefix and suffix. Closing moves the
    shorter side, advancing the head only for a moved prefix. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Cursor
variable {d : Cursor α}

def width (d : Cursor α) := d.selected.left
def base (d : Cursor α) := {d.v with items := d.survivors}
def shift (v : Ring α) (n : Nat) : Side → Ring α | .front => v.shift n v.items | .back => v
def side (d : Cursor α) := if d.selected.first < d.excess then Side.front else .back
def finish (d : Cursor α) := if d.width=0 then d.v else shift d.base d.width d.side
def cost (d : Cursor α) := if d.active ∨ d.width=0 then 0 else min d.selected.first d.excess

theorem Valid.span (h : d.Valid) : d.selected.first+d.width=d.selected.stop := Nat.add_sub_of_le h.selected.order
theorem Valid.survivors (h : d.Valid) : d.base.len = d.selected.first+d.excess := by
  have n := h.length
  have w := h.span
  have b := h.bound
  change d.survivors.length = d.v.len-d.width at n
  change d.survivors.length = d.selected.first+(d.v.len-d.selected.stop)
  omega
theorem Valid.space (h : d.Valid) : d.base.len+d.width ≤ d.base.cap := by
  have a := h.survivors
  have w := h.span
  have len := h.ring.bound
  have b := h.bound
  unfold excess at a
  change d.base.len+d.width ≤ d.v.cap; omega
theorem Valid.base (h : d.Valid) : d.base.Valid := ⟨h.ring.fits,h.ring.head,by have := h.space; omega⟩
theorem Valid.whole (h : d.Valid) (e : d.width=0) : d.survivors = d.v.items := by
  have size := h.span
  have same : d.selected.stop=d.selected.first := by omega
  simp [Cursor.survivors,same]
theorem Valid.result (h : d.Valid) : d.finish.Valid ∧ d.finish.items=d.survivors ∧ d.finish.cap=d.v.cap := by
  unfold finish
  split
  · exact ⟨h.ring,(h.whole (by assumption)).symm,rfl⟩
  · cases d.side
    · exact ⟨h.base.shift (by have := h.space; omega) h.base.bound,rfl,rfl⟩
    · exact ⟨h.base,rfl,rfl⟩

theorem Valid.no_width (h : d.Valid) (e : d.width=0) : d.image.storage = d.v.image.storage := by
  have w := h.span
  have a := h.first
  have b := h.stop
  have c := h.order
  have same : d.selected.stop=d.selected.first := by omega
  rw [h.closed (by unfold active; omega),same,Ring.no_gap]

end Cursor

end Drain

end Vive.Core.Reference.Library.WordDeque
