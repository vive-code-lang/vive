-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std.Data.HashSet.Lemmas

namespace Vive

variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]

omit [Hashable α] [LawfulHashable α] in
private theorem direct_iff (xs : List α) : allDistinct.direct xs ↔ xs.Nodup := by
  induction xs <;> simp_all [allDistinct.direct]

private theorem scan_iff (s : Std.HashSet α) (xs : List α) :
    allDistinct.scan s xs ↔ xs.Nodup ∧ ∀ y ∈ xs, s.contains y = false := by
  induction xs generalizing s with
  | nil => simp [allDistinct.scan]
  | cons x xs ih =>
    simp only [allDistinct.scan,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,
      Bool.and_eq_true,Bool.not_eq_true',ih,Std.HashSet.contains_insert,Bool.or_eq_false_iff,
      beq_eq_false_iff_ne,List.nodup_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨fresh,tail,rest⟩
      exact ⟨⟨fun mem => (rest x mem).1 rfl,tail⟩,fresh,fun y mem => (rest y mem).2⟩
    · rintro ⟨⟨ne,tail⟩,fresh,rest⟩
      exact ⟨fresh,tail,fun y mem => ⟨fun eq => ne (eq ▸ mem),rest y mem⟩⟩

theorem allDistinct_iff (xs : List α) : allDistinct xs ↔ xs.Nodup := by
  simp only [allDistinct]
  split <;> simp [direct_iff,scan_iff]

end Vive
