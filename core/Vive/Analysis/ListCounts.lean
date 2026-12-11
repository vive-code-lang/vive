-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Relate membership and multiplicity when a list represents distinct
    resources, lender indices or names. -/
namespace Vive.Analysis.ListCounts

section
variable {α : Type u} [BEq α] [LawfulBEq α] {xs : List α}

theorem nodup_iff : xs.Nodup ↔ ∀ k, xs.count k ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons,ih]
    constructor
    · rintro ⟨fresh,rest⟩ k
      by_cases same : x = k
      · subst k; simp [List.count_eq_zero.mpr fresh]
      · rw [List.count_cons_of_ne same]; exact rest k
    · intro all
      have first := all x
      rw [List.count_cons_self] at first
      refine ⟨List.count_eq_zero.mp (by omega),fun k => ?_⟩
      have bound := all k
      rw [List.count_cons] at bound
      omega

theorem count_one (distinct : xs.Nodup) (mem : x ∈ xs) : xs.count x = 1 := by
  have := nodup_iff.mp distinct x
  have := List.count_pos_iff.mpr mem
  omega

theorem count (distinct : xs.Nodup) (x : α) : xs.count x = if x ∈ xs then 1 else 0 := by
  split
  · exact count_one distinct ‹_›
  · exact List.count_eq_zero.mpr ‹_›

end

theorem perm_of_mem {α : Type u} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (b : ys.Nodup) (same : ∀ k, k ∈ xs ↔ k ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro k
  simp only [count a, count b, same]

end Vive.Analysis.ListCounts
