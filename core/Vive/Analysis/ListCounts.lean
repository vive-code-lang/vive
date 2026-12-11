-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Relate list membership, multiplicity and position for resources,
    actual arguments, lender indices and names. -/
namespace Vive.Analysis.ListCounts

theorem split_at {α : Type u} {xs : List α} {j : Nat} {x : α} (atJ : xs[j]? = some x) :
    xs.take j ++ x :: xs.drop (j+1) = xs := by
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp atJ
  rw [←eq,←List.drop_eq_getElem_cons valid,List.take_append_drop]

section
variable {α : Type u} {xs : List α} {x : α} {j k : Nat}

/-- The final position of a value in the ordered list. -/
abbrev Last (xs : List α) (x : α) (j : Nat) := xs[j]? = some x ∧ x ∉ xs.drop (j+1)

theorem Last.max (last : Last xs x j) (pos : xs[k]? = some x) : k ≤ j := by
  by_cases h : k ≤ j
  · exact h
  have later : (xs.drop (j+1))[k-(j+1)]? = some x := by
    rwa [List.getElem?_drop,show j+1+(k-(j+1)) = k by omega]
  exact (last.2 (List.mem_of_getElem? later)).elim

theorem Last.unique (a : Last xs x j) (b : Last xs x k) : j = k :=
  Nat.le_antisymm (b.max a.1) (a.max b.1)

theorem Last.prepend (last : Last xs x j) (before : List α) : Last (before ++ xs) x (before.length+j) := by
  refine ⟨?_,?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact last.1
  · simpa [List.drop_append, Nat.add_assoc] using last.2

theorem Last.append {after_ : List α} (last : Last xs x j) (away : x ∉ after_) :
    Last (xs ++ after_) x j := by
  have inside := (List.getElem?_eq_some_iff.mp last.1).1
  refine ⟨by rw [List.getElem?_append_left inside]; exact last.1,?_⟩
  rw [List.drop_append_of_le_length (show j+1 ≤ xs.length from inside)]
  simp [last.2,away]

variable [BEq α] [LawfulBEq α]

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

theorem last_position (present : x ∈ xs) : ∃ front later, xs = front ++ x :: later ∧ x ∉ later := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases again : x ∈ xs
    · obtain ⟨front,later,rfl,missing⟩ := ih again
      exact ⟨a::front,later,rfl,missing⟩
    exact ⟨[],xs,by rw [(List.mem_cons.mp present).resolve_right again]; rfl,again⟩

theorem Last.exists_of_mem (used : x ∈ xs) : ∃ j, Last xs x j := by
  obtain ⟨front,later,rfl,last⟩ := last_position used
  exact ⟨front.length,by simp,by simpa [List.drop_append] using last⟩

theorem Last.of_once (once : xs.count x = 1) (pos : xs[j]? = some x) : Last xs x j := by
  rw [←split_at pos,List.count_append,List.count_cons_self] at once
  exact ⟨pos,List.count_eq_zero.mp (by omega)⟩

theorem at_index (member : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  have found : xs.findIdx? (· == x) = some (xs.idxOf x) :=
    List.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨List.idxOf_lt_length member,rfl⟩
  obtain ⟨inside,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  rw [List.getElem?_eq_getElem inside,beq_iff_eq.mp hit]

theorem Last.of_nodup (unique : xs.Nodup) (pos : xs[j]? = some x) : Last xs x j :=
  Last.of_once (count_one unique (List.mem_of_getElem? pos)) pos

theorem Last.idxOf (unique : xs.Nodup) (member : x ∈ xs) : Last xs x (xs.idxOf x) :=
  Last.of_nodup unique (at_index member)

theorem unique_position (once : xs.count x = 1) (atJ : xs[j]? = some x) (atK : xs[k]? = some x) : j = k :=
  (Last.of_once once atJ).unique (Last.of_once once atK)

theorem distinct_position (distinct : xs.Nodup) (atJ : xs[j]? = some x) (atK : xs[k]? = some x) : j = k :=
  (Last.of_nodup distinct atJ).unique (Last.of_nodup distinct atK)

end

theorem perm_of_mem {α : Type u} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (b : ys.Nodup) (same : ∀ k, k ∈ xs ↔ k ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro k
  simp only [count a, count b, same]

end Vive.Analysis.ListCounts
