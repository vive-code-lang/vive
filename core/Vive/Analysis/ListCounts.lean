-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Relate list membership, multiplicity and position for resources,
    actual arguments, lender indices and names. -/
namespace Vive.Analysis.ListCounts

theorem split_at {α : Type u} {xs : List α} {j : Nat} {x : α} (atJ : xs[j]? = some x) :
    xs.take j ++ x :: xs.drop (j+1) = xs := by
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp atJ
  rw [←eq,←List.drop_eq_getElem_cons valid,List.take_append_drop]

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

variable {x : α} {j k : Nat}

theorem only_at (once : xs.count x = 1) (atJ : xs[j]? = some x) :
    x ∉ xs.take j ∧ x ∉ xs.drop (j+1) := by
  rw [←split_at atJ,List.count_append,List.count_cons_self] at once
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

theorem unique_position (once : xs.count x = 1) (atJ : xs[j]? = some x) (atK : xs[k]? = some x) : j = k := by
  have index {pos : Nat} (at_ : xs[pos]? = some x) : xs.idxOf x = pos := by
    rw [←split_at at_,List.idxOf_append,if_neg (only_at once at_).1,List.idxOf_cons_self,Nat.zero_add]
    exact List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1)
  exact (index atJ).symm.trans (index atK)

theorem distinct_position (distinct : xs.Nodup) (atJ : xs[j]? = some x) (atK : xs[k]? = some x) : j = k :=
  unique_position (count_one distinct (List.mem_of_getElem? atJ)) atJ atK

theorem last_position (present : x ∈ xs) : ∃ front later, xs = front ++ x :: later ∧ x ∉ later := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases again : x ∈ xs
    · obtain ⟨front,later,rfl,missing⟩ := ih again
      exact ⟨a::front,later,rfl,missing⟩
    exact ⟨[],xs,by rw [(List.mem_cons.mp present).resolve_right again]; rfl,again⟩

end

theorem perm_of_mem {α : Type u} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (b : ys.Nodup) (same : ∀ k, k ∈ xs ↔ k ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro k
  simp only [count a, count b, same]

end Vive.Analysis.ListCounts
