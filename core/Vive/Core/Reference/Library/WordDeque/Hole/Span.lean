-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Ring
import Vive.Core.Reference.Library.WordDeque.Image.Range

/-! Moving the vacancy along a straight part of the ring. Both directions
    transfer the same ordered residents between two overlapping intervals. -/
namespace Vive.Core.Reference.Library.WordDeque.Hole
open IndexedBuffer
variable {α : Type} [Resident α]

structure Span (v : Ring α) where
  valid : v.Valid
  low : Nat
  width : Nat
  space : v.len < v.cap
  within : low + width ≤ v.len
  straight : v.pos low + width < v.cap

namespace Span
variable {v : Ring α} (s : Span v)
def first (forward : Bool) := if forward then s.low else s.low+s.width
def source (forward : Bool) := if forward then v.pos s.low+1 else v.pos s.low
def hole (forward : Bool) := v.hole (s.first forward)

theorem position (bound : d ≤ s.width) : v.pos (s.low+d) = v.pos s.low+d := by
  have straight := s.straight
  have room := s.within
  have spare := s.space
  have head := s.valid.inside (by omega)
  unfold Ring.pos Cycle.after at straight ⊢
  split at straight <;> split <;> omega

private theorem cell (f) (bound : d < s.width) :
    (s.hole f).cell (s.source f + d) = v.items[s.low+d]? := by
  have room := s.within
  have spare := s.space
  cases f
  · change (v.hole (s.low+s.width)).cell (v.pos s.low+d) = _
    rw [←s.position (by omega),s.valid.hole_read _ (by omega),Ring.entry,if_neg (by omega),if_pos (by omega)]
  · change (v.hole s.low).cell (v.pos s.low+1+d) = _
    rw [show v.pos s.low+1+d = v.pos (s.low+(d+1)) by rw [s.position (by omega)]; omega,
      s.valid.hole_read _ (by omega),Ring.entry,if_neg (by omega),if_neg (by omega)]
    congr 1

private theorem vacancy (f) (a : Move.inside (s.source (!f)) s.width j)
    (b : ¬Move.inside (s.source f) s.width j) : (s.hole f).cell j = none := by
  have room := s.within
  have spare := s.space
  have p : j = v.pos (s.first f) := by
    cases f <;> simp [Move.inside,source,first,s.position (Nat.le_refl s.width)] at * <;> omega
  rw [p,hole,s.valid.vacancy_at]
  unfold first; split <;> omega

theorem movable (f) : (s.hole f).Movable (s.source f) (s.source (!f)) s.width := by
  have straight := s.straight
  have room := s.within
  have fits (side) : s.source side + s.width ≤ v.cap := by
    unfold source; split <;> omega
  refine ⟨fits f,fits (!f),?_,fun _ => s.vacancy f⟩
  intro j hj
  unfold Move.inside at hj
  let d := j - s.source f
  have nd : d < s.width := by unfold d; omega
  have id : j = s.source f + d := by unfold d; omega
  rw [id,s.cell f nd, Ring.get_eq (by omega)]
  rfl

private theorem outside (f) (lt : j < v.cap)
    (a : ¬Move.inside (s.source f) s.width j)
    (b : ¬Move.inside (s.source (!f)) s.width j) :
    (s.hole f).cell j = (s.hole (!f)).cell j := by
  by_cases zero : s.width = 0
  · simp [hole,first,zero]
  have ends : j < v.pos s.low ∨ v.pos s.low+s.width < j := by
    cases f <;> simp [source,Move.inside] at a b <;> omega
  have out : v.offset j < s.low ∨ s.low+s.width < v.offset j := by
    by_cases h : v.offset j < s.low ∨ s.low+s.width < v.offset j
    · exact h
    have pos := s.position (d:=v.offset j-s.low) (by omega)
    have inv : v.pos (v.offset j) = j := Cycle.after_distance (s.valid.inside (by omega)) lt
    rw [show s.low+(v.offset j-s.low) = v.offset j by omega,inv] at pos
    omega
  change v.entry (s.first f) (v.offset j) = v.entry (s.first (!f)) (v.offset j)
  have same : v.entry s.low (v.offset j) = v.entry (s.low+s.width) (v.offset j) := by
    unfold Ring.entry
    rcases out with h | h
    · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  cases f <;> first | exact same | exact same.symm

theorem move (f) :
    ((s.hole f).transfer (s.source f) (s.source (!f)) s.width).storage = (s.hole (!f)).storage := by
  apply Image.congr_storage
  · rfl
  · rfl
  intro j lt
  change Move.effect (s.hole f).cell (s.source f) (s.source (!f)) s.width j = _
  unfold Move.effect
  split
  · rename_i b
    let d := j-s.source (!f)
    have bd : d < s.width := by unfold Move.inside at b; unfold d; omega
    have id : j = s.source (!f) + d := by unfold Move.inside at b; unfold d; omega
    change (s.hole f).cell (s.source f + d) = (s.hole (!f)).cell j
    rw [id,s.cell f bd,s.cell (!f) bd]
  · split
    · rename_i b a
      exact (s.vacancy (!f) (by simpa using a) b).symm
    · rename_i b a
      exact s.outside f lt a b

end Span
end Vive.Core.Reference.Library.WordDeque.Hole

