-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Cursor

/-! The original selection and both cursor endpoints are bounded
    by a word-sized valid ring. The remaining count is its unsigned
    endpoint difference. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Cursor.Valid
variable {d : Cursor α}

theorem stop_fit (h : d.Valid) : d.selected.stop < 2^64 := Nat.lt_of_le_of_lt h.bound h.ring.length
theorem first_fit (h : d.Valid) : d.selected.first < 2^64 := Nat.lt_of_le_of_lt h.selected.order h.stop_fit
theorem back_fit (h : d.Valid) : d.unread.stop < 2^64 := Nat.lt_of_le_of_lt h.stop h.stop_fit
theorem front_fit (h : d.Valid) : d.unread.first < 2^64 := Nat.lt_of_le_of_lt h.order h.back_fit
theorem excess_fit (h : d.Valid) : d.excess < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) h.ring.length
theorem empty (h : d.Valid) : d.unread.first = d.unread.stop ↔ ¬d.active := by
  have := h.order; unfold active; omega
theorem count_empty (h : d.Valid) (done : ¬d.active) : d.count = d.survivors.length := by
  rw [←h.total,(h.exhausted done .front).1]; rfl
end Cursor.Valid

end Drain

end Vive.Core.Reference.Library.WordDeque
