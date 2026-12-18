-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Analysis

variable {α : Type} [BEq α] [Hashable α]

/-- Remaining keys in a finite traversal. This list occurs in termination proofs. -/
def unseen (keys : List α) (seen : Std.HashSet α) := keys.filter fun k => !seen.contains k

omit [Hashable α] in
/-- Discovering a fresh key strictly reduces the number left, even if keys repeat. -/
theorem discover_lt [LawfulBEq α] {keys : List α} (seen : α → Bool) (key : n ∈ keys) (fresh : ¬seen n) :
    (keys.filter (fun k => !(n == k || seen k))).length < (keys.filter (!seen ·)).length := by
  simp only [Bool.not_or, ← List.filter_filter, List.length_filter_lt_length_iff_exists]
  exact ⟨n, by simp [key,fresh], by simp⟩

theorem unseen_insert_lt [LawfulBEq α] [LawfulHashable α] {seen : Std.HashSet α} (key : n ∈ keys)
    (fresh : ¬seen.contains n) : (unseen keys (seen.insert n)).length < (unseen keys seen).length := by
  simpa only [unseen, Std.HashSet.contains_insert] using discover_lt seen.contains key fresh

end Vive.Analysis
