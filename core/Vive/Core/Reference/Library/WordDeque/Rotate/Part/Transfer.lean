-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Order
import Vive.Core.Reference.Library.WordDeque.Image.Range

/-! A contiguous piece of a sparse rotation. The destination may overlap
    the source. Every other slot it covers is vacant. -/
namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open IndexedBuffer
variable {α : Type} [Resident α] {v : Ring α} {q : Operation} {n i j : Nat}

def src (q : Operation) (v : Ring α) (n : Nat) := v.pos (source v.len n q)
def dst (q : Operation) (v : Ring α) (n : Nat) := v.pos (dest v.len v.cap n q)

structure Straight (q : Operation) (v : Ring α) (n : Nat) : Prop where
  positive : 0 < n
  fits : n ≤ v.len
  spare : v.len < v.cap
  start : src q v n + n ≤ v.cap
  target : dst q v n + n ≤ v.cap

namespace Straight
variable (s : Straight q v n) (h : v.Valid)
local notation "a" => source v.len n q
local notation "b" => dest v.len v.cap n q

include s in
theorem live : a+n ≤ v.len := by
  have := s.fits
  cases q <;> dsimp [source] <;> omega
include s in
theorem space : b < v.cap := by
  have := s.spare
  have := s.positive
  cases q <;> dsimp [dest] <;> omega

include h in
private theorem hit (start : j ≤ v.cap) (linear : v.pos j + n ≤ v.cap) (lt : i < v.cap) :
    Move.inside (v.pos j) n (v.pos i) ↔ Cycle.distance v.cap j i < n := by
  rw [←h.distance start lt]
  have := h.position lt
  unfold Move.inside Cycle.distance
  split <;> omega

include h s in
private theorem along (lt : i < n) : src q v n+i = v.pos (a+i) := by
  have lim := s.start
  have := s.live
  have := s.spare
  have small := h.inside (by omega)
  unfold src Ring.pos Cycle.after at lim ⊢
  split <;> split <;> split at lim <;> omega

include h s in
theorem movable : Image.Movable v.image (src q v n) (dst q v n) n := by
  refine ⟨s.start,s.target,?_,?_⟩
  · intro k inside
    let i := k-src q v n
    have lt : i < n := by unfold Move.inside at inside; unfold i; omega
    have low := s.live
    have valid : a+i < v.len := by omega
    have at_ := h.indexed (Nat.lt_trans valid s.spare)
    rw [←along s h lt, show src q v n+i=k by unfold i;have := inside.1;omega] at at_
    rw [at_,getElem?_pos v.items _ valid];rfl
  · intro k inside outside
    have lt : k < v.cap := Nat.lt_of_lt_of_le inside.2 s.target
    have small := h.inside (by omega)
    have hi : v.offset k < v.cap := Cycle.distance_lt small lt
    have loc : v.pos (v.offset k) = k := Cycle.after_distance small lt
    rw [←loc] at inside outside ⊢
    have far := (hit h (Nat.le_of_lt s.space) s.target hi).mp inside
    have lo := s.live
    have upper := s.spare
    have off := mt (hit h (show a ≤ v.cap by omega) s.start hi).mpr outside
    rw [h.indexed hi,getElem?_neg v.items _ (Nat.not_lt.mpr (fresh q s.fits s.spare far (Nat.le_of_not_gt off)))]

include h s in
theorem rotated_storage :
    (v.image.transfer (src q v n) (dst q v n) n).storage = (turn q v n).image.storage := by
  have limit := s.spare
  have left := s.live
  have right := Nat.le_of_lt s.space
  have cut : q.cut v.cap n ≤ v.cap := by cases q <;> dsimp [Operation.cut] <;> omega
  apply h.same
  · rfl
  · rfl
  · exact (length q v n).symm
  intro j lt
  change Move.effect _ (v.pos a) (v.pos b) n (v.pos j) = (v.shift _ _).image.cell (v.pos j)
  rw [h.shifted cut lt,rotated q v.items s.fits s.spare lt,show v.items.length = v.len from rfl]
  unfold Move.effect
  simp only [hit h right s.target lt,hit h (show a ≤ v.cap by omega) s.start lt,h.indexed lt]
  by_cases taken : Cycle.distance v.cap b j < n
  · rw [if_pos taken,if_pos taken]
    have inside := (hit h right s.target lt).mpr taken
    have delta : Cycle.distance v.cap b j = v.pos j-v.pos b := by
      rw [←h.distance right lt,Cycle.distance,if_pos inside.1]
    rw [←delta]
    change v.image.cell (src q v n + _) = _
    rw [along s h taken,h.indexed (by omega)]
  · rw [if_neg taken,if_neg taken]

end Straight
end Vive.Core.Reference.Library.WordDeque.Rotate.Part
