-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace Vive.Core

/-- Count all actuals of a call, including those passed by value. -/
def slotCounts (indices : List Nat) : Std.HashMap Nat Nat :=
  indices.foldl (fun table i => table.alter i fun n => some (n.getD 0 + 1)) {}

theorem slotCounts_eq (indices : List Nat) (i : Nat) :
    (slotCounts indices).getD i 0 = indices.count i := by
  rw [slotCounts,List.foldl_eq_foldr_reverse,← List.count_reverse]
  generalize indices.reverse = xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldr_cons]
    by_cases same : j = i
    · subst j
      simp [← Std.HashMap.getD_eq_getD_getElem?,ih]
    · simp [Std.HashMap.getD_alter,same,ih]

end Vive.Core
