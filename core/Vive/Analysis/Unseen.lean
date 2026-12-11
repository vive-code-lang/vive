-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Analysis

variable {α : Type} [BEq α] [Hashable α]

/-- Remaining keys in a finite traversal. This list occurs in termination proofs. -/
def unseen (keys : List α) (seen : Std.HashSet α) := keys.filter fun k => !seen.contains k

theorem unseen_insert_lt [LawfulBEq α] [LawfulHashable α] {seen : Std.HashSet α} (key : n ∈ keys)
    (fresh : ¬seen.contains n) : (unseen keys (seen.insert n)).length < (unseen keys seen).length := by
  let keep := fun k => !(n == k)
  have h : n ∈ unseen keys seen := by simp [unseen,key,fresh]
  have eq : unseen keys (seen.insert n) = (unseen keys seen).filter keep := by
    simp [unseen,keep,List.filter_filter,Std.HashSet.contains_insert,Bool.not_or]
  rw [eq]
  refine Nat.lt_of_le_of_ne (List.length_filter_le ..) ?_
  intro same
  have := List.length_filter_eq_length_iff.mp same n h
  simp [keep] at this

end Vive.Analysis
