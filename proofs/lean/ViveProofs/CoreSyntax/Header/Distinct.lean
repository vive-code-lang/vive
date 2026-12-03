-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std.Data.HashSet.Lemmas

/-! The hash-based source uniqueness check is a decision procedure for
    distinct declarations in the input list. -/

namespace ViveProofs.CoreSyntax

variable {α : Type} [BEq α] [Hashable α]

private abbrev Scan (α : Type) [BEq α] [Hashable α] := MProd (Option Bool) (Std.HashSet α)

private def step (x : α) (s : Scan α) : Id (ForInStep (Scan α)) :=
  if s.2.contains x then .done ⟨some false,s.2⟩ else .yield ⟨none,s.2.insert x⟩

private def read (seen : Std.HashSet α) (xs : List α) :=
  match (forIn xs ⟨none,seen⟩ step).run.1 with | none => true | some b => b

private theorem read_cons (s : Std.HashSet α) (x : α) (xs : List α) :
    read s (x :: xs) = (if s.contains x then false else read (s.insert x) xs) := by
  unfold read
  rw [List.forIn_cons]
  cases h : s.contains x <;> simp [step, h] <;> rfl

variable [LawfulBEq α] [LawfulHashable α]

private theorem read_iff (s : Std.HashSet α) (xs : List α) :
    read s xs ↔ xs.Nodup ∧ ∀ y ∈ xs, s.contains y = false := by
  induction xs generalizing s with
  | nil => simp [read, Id.run]
  | cons x xs ih =>
    rw [read_cons]
    cases h : s.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, List.nodup_cons, List.forall_mem_cons, h, true_and]
      constructor
      · rintro ⟨tail, rest⟩
        exact ⟨⟨fun mem => (rest x mem).1 rfl, tail⟩, fun y mem => (rest y mem).2⟩
      · rintro ⟨⟨ne, tail⟩, rest⟩
        exact ⟨tail, fun y mem => ⟨fun eq => ne (eq ▸ mem), rest y mem⟩⟩
    · simp [h]

theorem allDistinct_iff (xs : List α) : Vive.allDistinct xs ↔ xs.Nodup := by
  match xs with
  | [] | [_] => simp [Vive.allDistinct]
  | x :: y :: tail =>
    change read {} (x :: y :: tail) ↔ _
    simp [read_iff]

end ViveProofs.CoreSyntax
