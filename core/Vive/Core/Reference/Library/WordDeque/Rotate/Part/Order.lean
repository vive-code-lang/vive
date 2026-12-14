-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Ring

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
variable {α : Type} {len cap n i : Nat}

def source (len k : Nat) : Operation → Nat | .left => 0 | .right => len-k
def dest (len cap k : Nat) : Operation → Nat | .left => len | .right => cap-k

/-- An interval that lands outside its own source covers only vacancies. -/
theorem fresh (q : Operation) (fit : n ≤ len) (spare : len < cap)
    (hit : Cycle.distance cap (dest len cap n q) i < n)
    (miss : n ≤ Cycle.distance cap (source len n q) i) : len ≤ i := by
  cases q <;> dsimp [dest,source,Cycle.distance] at hit miss <;> split at hit <;> split at miss <;> omega

private theorem left (xs : List α) (fit : n ≤ xs.length) (spare : xs.length < cap) :
    (cut xs n)[Cycle.distance cap n i]? =
    if Cycle.distance cap xs.length i < n then xs[Cycle.distance cap xs.length i]?
    else if i < n then none else xs[i]? := by
  rw [atIndex xs fit]
  by_cases hit : Cycle.distance cap xs.length i < n
  · have idx : Cycle.distance cap n i = xs.length-n+Cycle.distance cap xs.length i := by
      unfold Cycle.distance at hit ⊢; split at hit <;> split <;> omega
    rw [idx, if_neg (by omega), if_pos (by omega), if_pos hit, Nat.add_sub_cancel_left]
  · rw [if_neg hit]
    by_cases removed : i < n
    · have vacant : xs.length ≤ Cycle.distance cap n i := by
        unfold Cycle.distance at hit ⊢; split at hit <;> split <;> omega
      rw [if_neg (by omega), if_neg (by omega), if_pos removed]
    · have idx : Cycle.distance cap n i = i-n := by rw [Cycle.distance, if_pos (by omega)]
      rw [if_neg removed, idx]
      by_cases live : i < xs.length
      · rw [if_pos (by omega),Nat.add_sub_of_le (by omega : n ≤ i)]
      · unfold Cycle.distance at hit
        rw [if_pos (by omega)] at hit
        rw [if_neg (by omega), if_neg (by omega), getElem?_neg xs i live]

private theorem right (xs : List α) (fit : n ≤ xs.length) (spare : xs.length < cap) (hi : i < cap) :
    (cut xs (xs.length-n))[Cycle.distance cap (cap-n) i]? =
    if Cycle.distance cap (cap-n) i < n then xs[xs.length-n+Cycle.distance cap (cap-n) i]?
    else if Cycle.distance cap (xs.length-n) i < n then none else xs[i]? := by
  rw [atIndex xs (by omega),show xs.length-(xs.length-n) = n by omega]
  split
  · rfl
  · rename_i missed
    have idx : Cycle.distance cap (cap-n) i = i+n := by
      unfold Cycle.distance at missed ⊢; split at missed <;> split <;> omega
    have take : Cycle.distance cap (xs.length-n) i < n ↔ xs.length-n ≤ i ∧ i < xs.length := by
      unfold Cycle.distance; split <;> omega
    simp only [take,idx,Nat.add_sub_cancel]
    by_cases live : i < xs.length
    · split <;> split <;> first | rfl | omega
    · rw [if_neg (by omega),if_neg (by omega),getElem?_neg xs i live]

theorem rotated (q : Operation) (xs : List α) (fit : n ≤ xs.length) (spare : xs.length < cap)
    (hi : i < cap) :
    (order q xs n)[Cycle.distance cap (q.cut cap n) i]? =
    if Cycle.distance cap (dest xs.length cap n q) i < n then
      xs[source xs.length n q + Cycle.distance cap (dest xs.length cap n q) i]?
    else if Cycle.distance cap (source xs.length n q) i < n then none else xs[i]? := by
  cases q
  · simpa [order,Operation.cut,source,dest,Cycle.distance] using left (i:=i) xs fit spare
  · exact right xs fit spare hi

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
