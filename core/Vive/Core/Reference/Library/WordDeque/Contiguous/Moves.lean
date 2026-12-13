-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Contiguous.Layout

/-! The two sparse paths move one run clear of the other, then
    place the two runs in logical order. The dense paths pack the
    runs in reverse order for one adjacent exchange. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

variable {v : Ring α} {a b d : Nat}

structure Transfer (s : Image α) (first stop dst : Nat) (t : Image α) : Prop where
  ordered : first ≤ stop
  valid : s.Movable first dst (stop-first)
  result : s.transfer first dst (stop-first) = t

private theorem headMove (h : Space v) (src : a+v.high ≤ v.cap) (dst : d+v.high ≤ v.cap)
    (s : separate a v.high b v.low) (t : separate d v.high b v.low) :
    Transfer (parts v a b) a (a+v.high) d (parts v d b) := by
  rw [←front_size h.wraps] at src dst s t ⊢
  rw [←back_size] at s t
  obtain ⟨ok,eq⟩ := move src dst s t
  exact ⟨by omega,by simpa [parts,Nat.add_sub_cancel_left] using ok,by simpa [parts,Nat.add_sub_cancel_left] using eq⟩

private theorem tailMove (h : Space v) (src : b+v.low ≤ v.cap) (dst : d+v.low ≤ v.cap)
    (s : separate a v.high b v.low) (t : separate a v.high d v.low) :
    Transfer (parts v a b) b (b+v.low) d (parts v a d) := by
  rw [←front_size h.wraps] at s t
  rw [←back_size] at src dst s t ⊢
  obtain ⟨ok,eq⟩ := move_other src dst s t
  exact ⟨by omega,by simpa [parts,Nat.add_sub_cancel_left] using ok,by simpa [parts,Nat.add_sub_cancel_left] using eq⟩

def orig (v : Ring α) := if v.wraps then parts v v.head 0 else v.image
def shifted (v : Ring α) := parts v v.head v.high

theorem orig_eq (h : v.Valid) : (orig v).storage = v.image.storage := by
  unfold orig; split
  · exact (initial h (by assumption)).symm
  · rfl

theorem toward_front (h : Space v) (fit : v.high ≤ free v) :
    Transfer (orig v) 0 v.low v.high (shifted v) ∧
    Transfer (shifted v) v.head v.cap 0 (linear v 0) := by
  have H := h.start
  have E := h.finish
  unfold orig shifted
  rw [if_pos h.wraps]
  have A := tailMove (a := v.head) (b := 0) (d := v.high) h (by omega) (by omega) (.inr (by omega)) (.inr (by omega))
  have B := headMove (a := v.head) (b := v.high) (d := 0) h (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  have finish := ordered (d := 0) h.wraps
  simp only [Nat.zero_add] at finish A
  rw [E,finish] at B
  exact ⟨A,B⟩

theorem pack_front (h : Space v) : Transfer (orig v) v.head v.cap v.low (reversed v 0) := by
  have H := h.start
  have E := h.finish
  have A := headMove (a := v.head) (b := 0) (d := v.low) h (by omega) (by omega) (.inr (by omega)) (.inr (by omega))
  have finish := backward v 0
  simp only [Nat.zero_add] at finish
  simpa [orig,h.wraps,E,finish] using A

theorem toward_back (h : Space v) (fit : v.low ≤ free v) :
    Transfer (reversed v 0) 0 v.low v.len (linear v v.low) := by
  have H := h.start
  have E := h.finish
  have W : v.low+v.high=v.len := (Nat.add_comm ..).trans h.width
  have A := tailMove (a := v.low) (b := 0) (d := v.len) h (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  have start := backward v 0
  have finish := ordered (d := v.low) h.wraps
  rw [W] at finish
  simp only [Nat.zero_add] at start A
  rwa [start,finish] at A

theorem pack_back (h : Space v) : Transfer (orig v) 0 v.low (free v) (reversed v (free v)) := by
  have H := h.start
  have E := h.finish
  have A := tailMove (a := v.head) (b := 0) (d := free v) h (by omega) (by omega) (.inr (by omega)) (.inr (by omega))
  have finish := backward v (free v)
  rw [H] at finish
  simpa [orig,h.wraps,finish] using A

theorem already_packed (h : Space v) (dense : free v = 0) : orig v = reversed v 0 := by
  have H := h.start
  have finish := backward v (free v)
  rw [H,dense] at finish
  simpa [orig,h.wraps] using finish

end Contiguous

end Vive.Core.Reference.Library.WordDeque
