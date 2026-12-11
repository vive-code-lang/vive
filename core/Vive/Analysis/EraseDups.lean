-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Removing duplicate list elements preserves membership and the
    order of first occurrences. -/
namespace Vive

theorem mem_eraseDups [BEq α] [LawfulBEq α] (r : α) (xs : List α) :
    r ∈ xs.eraseDups ↔ r ∈ xs := by
  have aux (xs acc : List α) : r ∈ List.eraseDups.loop xs acc ↔ r ∈ xs ∨ r ∈ acc := by
    induction xs generalizing acc with
    | nil => simp [List.eraseDups.loop]
    | cons x xs ih =>
      cases h : acc.elem x <;> simp only [List.eraseDups.loop, h, ih, List.mem_cons]
      · simp only [or_assoc, or_left_comm]
      · have hit : x ∈ acc := by simpa using h
        by_cases eq : r = x <;> simp [eq, hit]
  simpa [List.eraseDups] using aux xs []

theorem eraseDups_snoc [BEq α] [LawfulBEq α] (xs : List α) (n : α) :
    (xs ++ [n]).eraseDups = (if n ∈ xs.eraseDups then xs.eraseDups else xs.eraseDups ++ [n]) := by
  have aux (ds acc : List α) :
      List.eraseDups.loop (ds ++ [n]) acc =
        (if n ∈ List.eraseDups.loop ds acc then List.eraseDups.loop ds acc
          else List.eraseDups.loop ds acc ++ [n]) := by
    induction ds generalizing acc with
    | nil => by_cases eq : n ∈ acc <;> simp [List.eraseDups.loop, eq]
    | cons k ds ih => by_cases eq : k ∈ acc <;> simp [List.eraseDups.loop, eq, ih]
  exact aux xs []

end Vive
