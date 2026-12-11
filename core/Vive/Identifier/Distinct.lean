-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std.Data.HashSet.Lemmas

namespace Vive

variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]

omit [Hashable α] [LawfulHashable α] in
private theorem direct_iff (xs : List α) : duplicate?.direct xs = none ↔ xs.Nodup := by
  induction xs with
  | nil => simp [duplicate?.direct]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [duplicate?.direct,h,ih]

private theorem scan_iff (s : Std.HashSet α) (xs : List α) :
    duplicate?.scan s xs = none ↔ xs.Nodup ∧ ∀ y ∈ xs, s.contains y = false := by
  induction xs generalizing s with
  | nil => simp [duplicate?.scan]
  | cons x xs ih =>
    simp only [duplicate?.scan,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,
      List.nodup_cons,List.forall_mem_cons]
    cases s.contains x
    · simp only [Bool.false_eq_true,if_false,ih,Std.HashSet.contains_insert,Bool.or_eq_false_iff,
        beq_eq_false_iff_ne,true_and]
      constructor
      · rintro ⟨tail,rest⟩
        exact ⟨⟨fun mem => (rest x mem).1 rfl,tail⟩,fun y mem => (rest y mem).2⟩
      · rintro ⟨⟨ne,tail⟩,rest⟩
        exact ⟨tail,fun y mem => ⟨fun eq => ne (eq ▸ mem),rest y mem⟩⟩
    · simp

theorem duplicate?_none (xs : List α) : duplicate? xs = none ↔ xs.Nodup := by
  simp only [duplicate?]
  split <;> simp [direct_iff,scan_iff]

omit [Hashable α] [LawfulHashable α] in
private theorem direct_hit {xs : List α} (hit : duplicate?.direct xs = some x) :
    2 ≤ xs.count x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [duplicate?.direct] at hit
    split at hit
    · rename_i mem
      cases Option.some.inj hit
      rw [List.count_cons_self]
      exact Nat.succ_le_succ (List.count_pos_iff.mpr (by simpa using mem))
    · rw [List.count_cons]
      exact Nat.le_trans (ih hit) (Nat.le_add_right ..)

private theorem scan_hit {s : Std.HashSet α} {xs : List α} (hit : duplicate?.scan s xs = some x) :
    2 ≤ xs.count x + (if s.contains x then 1 else 0) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    simp only [duplicate?.scan, Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd] at hit
    split at hit
    · rename_i seen
      cases Option.some.inj hit
      simp [seen, List.count_cons_self]
    · have rest := ih hit
      rw [Std.HashSet.contains_insert] at rest
      rw [List.count_cons]
      cases ey : y == x <;> cases sx : s.contains x <;>
        simp only [ey,sx,Bool.false_or,Bool.true_or,Bool.false_eq_true,if_true,if_false] at rest ⊢ <;> omega

/-- A reported name occurs at least twice, independent of the lookup strategy. -/
theorem duplicate?_repeated {xs : List α} (hit : duplicate? xs = some x) : 2 ≤ xs.count x := by
  simp only [duplicate?] at hit
  split at hit
  · exact direct_hit hit
  · simpa using scan_hit hit

theorem allDistinct_iff (xs : List α) : allDistinct xs ↔ xs.Nodup := by
  simp [allDistinct,duplicate?_none]

/-- Decide uniqueness in a typing judgment using the same scan as declaration admission. -/
@[inline] def decideDistinct (xs : List α) : Decidable xs.Nodup :=
  decidable_of_iff (allDistinct xs = true) (allDistinct_iff xs)

theorem Identifier.distinct_iff [ToString α] {xs : List α} {u : Unit} :
    Identifier.distinct kind xs name = .ok u ↔ xs.Nodup := by
  cases u
  rw [← duplicate?_none]
  unfold Identifier.distinct
  cases duplicate? xs <;> simp

end Vive
