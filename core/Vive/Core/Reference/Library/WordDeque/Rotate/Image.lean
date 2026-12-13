-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Ring

/-! In a sparse ring a unit turn is one physical move. Its origin
    is occupied and the slot just beyond the opposite end is vacant. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

private theorem front (xs : List β) (pos : 0 < xs.length) (spare : xs.length < cap_) (i : Nat) :
    (cut xs 1)[Cycle.distance cap_ 1 i]? =
      if xs.length = i then xs[0]? else if 0 = i then none else xs[i]? := by
  rw [atIndex xs pos]
  by_cases z : i = 0
  · subst i
    have base : Cycle.distance cap_ 1 0 = cap_-1 := rfl
    rw [base,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  have base : Cycle.distance cap_ 1 i = i-1 := if_pos (by omega)
  rw [base]
  by_cases eq : xs.length = i
  · rw [if_neg (by omega),if_pos (by omega),if_pos eq,show i-1-(xs.length-1)=0 by omega]
  rw [if_neg eq,if_neg (show ¬0=i by omega)]
  by_cases lt : i < xs.length
  · rw [if_pos (by omega),Nat.add_sub_of_le (show 1 ≤ i by omega)]
  · rw [if_neg (by omega),if_neg (by omega),getElem?_neg xs i lt]

private theorem back (xs : List β) (pos : 0 < xs.length) (lt : i < cap_) :
    (cut xs (xs.length-1))[Cycle.distance cap_ (cap_-1) i]? =
      if cap_-1 = i then xs[xs.length-1]? else if xs.length-1 = i then none else xs[i]? := by
  rw [atIndex xs (Nat.sub_le ..)]
  rw [show xs.length-(xs.length-1)=1 by omega]
  by_cases last : cap_-1 = i
  · have d : Cycle.distance cap_ (cap_-1) i = 0 := by simp [Cycle.distance,last]
    rw [d,if_pos (by omega),if_pos last,Nat.add_zero]
  have d : Cycle.distance cap_ (cap_-1) i = i+1 := by unfold Cycle.distance; split <;> omega
  rw [d,if_neg (by omega),if_neg last]
  by_cases end_ : xs.length-1 = i
  · rw [if_neg (by omega),if_pos end_]
  rw [if_neg end_]
  by_cases small : i < xs.length
  · rw [if_pos (by omega),Nat.add_sub_cancel]
  · rw [if_neg (by omega),getElem?_neg xs i small]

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
  cases q
  · exact (front v.items active spare i).symm
  · exact (back v.items active lt).symm

end Rotate

end Vive.Core.Reference.Library.WordDeque
