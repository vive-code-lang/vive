-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed

namespace Vive.Analysis.Indexed

/-- Positions of matching entries, in declaration order. -/
abbrev matching (xs : List α) (accept : α → Bool) :=
  filterMap xs fun i x => if accept x then some i else none

theorem mem_matching {xs : List α} {accept : α → Bool} {i : Nat} :
    i ∈ matching xs accept ↔ xs[i]?.any accept := by
  simp [matching,filterMap,List.mem_zipIdx_iff_getElem?]
  cases xs[i]? <;> simp

theorem lt_of_matching {xs : List α} {accept : α → Bool} {i : Nat}
    (hit : i ∈ matching xs accept) : i < xs.length := by
  have found := mem_matching.mp hit
  cases slot : xs[i]? with
  | none => simp [slot] at found
  | some _ => exact (List.getElem?_eq_some_iff.mp slot).1

end Vive.Analysis.Indexed
