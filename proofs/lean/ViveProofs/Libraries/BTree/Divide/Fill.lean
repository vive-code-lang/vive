-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Slice

namespace ViveProofs.Libraries.BTree.Divide.Slice

open Vive.Core Reference
variable {v : Arena} (x : Slice v)

def pos (back : Bool) (i : Nat) := if back then x.n-i-1 else i
theorem low (back : Bool) (lt : i<x.n) : x.pos back i<x.n := by unfold pos;split <;> omega
theorem inverse (back : Bool) (lt : i<x.n) : x.pos back (x.pos back i)=i := by
  cases back <;> simp [pos];omega

/-- Endpoint collection fills from the chosen end. A bulk transfer
    always fills the destination in descending order. -/
structure Fill (back : Bool) (n : Nat) (dst : Array (Option Value)) : Prop where
  size : dst.size=x.capacity
  entry : ∀ i, i<x.n → dst[x.pos back i]? =
    some (if i<n then some (v.pair (x.start+x.pos back i)) else none)
  rest : ∀ i, x.n≤i → dst[i]?.join=none

namespace Fill

variable {x} {back : Bool} {dst : Array (Option Value)}

theorem empty (x : Slice v) (back : Bool) :
    x.Fill back 0 (Array.replicate x.capacity none) := by
  refine ⟨Array.size_replicate,fun i lt => ?_,fun i _ => ?_⟩
  · have room := Nat.lt_of_lt_of_le (x.low back lt) x.limit
    simp [room]
  by_cases room : i<x.capacity <;> simp [room]

theorem open_ (a : x.Fill back k dst) (lt : k<x.n) : dst[x.pos back k]?=some none := by
  simpa using a.entry _ lt

theorem put (a : x.Fill back k dst) (lt : k<x.n) :
    x.Fill back (k+1) (dst.set! (x.pos back k) (some (v.pair (x.start+x.pos back k)))) := by
  have end_ := x.low back lt
  have room : x.pos back k<dst.size := by rw [a.size];exact Nat.lt_of_lt_of_le end_ x.limit
  refine ⟨by simpa using a.size,fun i live => ?_,fun j after => ?_⟩
  · by_cases here : k=i
    · subst i;simp [room]
    have diff : x.pos back k≠x.pos back i := by
      intro eq
      exact here (by rw [←x.inverse back lt,eq,x.inverse back live])
    have hit := a.entry _ live
    by_cases lo : i<k
    · simpa [diff,lo,show i<k+1 by omega] using hit
    simpa [diff,lo,show ¬i<k+1 by omega] using hit
  have diff : x.pos back k≠j := by omega
  simpa [diff] using a.rest j after

theorem done (a : x.Fill back x.n dst) : dst=x.cells := by
  apply Array.ext_getElem?
  intro i
  by_cases low : i<x.n
  · rw [x.get low]
    have hit := a.entry _ (x.low back low)
    rw [x.inverse back low,if_pos (x.low back low)] at hit
    exact hit
  have same := (a.rest i (by omega)).trans (x.vacant (j:=i) (by omega)).symm
  have size := a.size.trans x.size.symm
  by_cases room : i<dst.size
  · have inside : i<x.cells.size := by omega
    simpa [room,inside] using same
  rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]

end Fill
end ViveProofs.Libraries.BTree.Divide.Slice
