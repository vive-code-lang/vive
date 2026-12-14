-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Order

/-! In a sparse ring a unit turn is one physical move. Its origin
    is occupied and the slot just beyond the opposite end is vacant. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

private theorem single {cap i j : Nat} (a : j < cap) : Cycle.distance cap j i < 1 ↔ j=i := by
  unfold Cycle.distance;split <;> omega

theorem moved (q : Operation) {v : Ring α} (h : v.Valid) (active : 0 < v.len) (spare : v.len < v.cap) :
    (v.image.move (fromPos q v) (toPos q v)).storage = (one q v).image.storage := by
  have a := Nat.lt_trans (origin q active) spare
  have b := (space q spare).2
  apply h.same
  · rfl
  · rfl
  · exact (size ..).symm
  intro i lt
  unfold fromPos toPos one turn
  have cut : q.cut v.cap 1 ≤ v.cap := by cases q <;> simp [Operation.cut]; omega
  rw [h.moved a b lt,h.indexed a,h.indexed lt,h.shifted cut lt]
  rw [Part.rotated q v.items active spare lt]
  have src_ : Part.source v.len 1 q = src v q := by cases q <;> rfl
  have dst_ : Part.dest v.len v.cap 1 q = dst v q := by cases q <;> rfl
  simp only [Ring.len] at src_ dst_
  simp only [src_,dst_,single a,single b]
  by_cases hit : dst v q = i
  · have z : Cycle.distance v.cap (dst v q) i = 0 := by have := (single b).mpr hit;omega
    rw [if_pos hit,if_pos hit,z,Nat.add_zero]
  · rw [if_neg hit,if_neg hit]

end Rotate

end Vive.Core.Reference.Library.WordDeque
