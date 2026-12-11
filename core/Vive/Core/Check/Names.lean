-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Distinct
import Vive.Core.Check.Parameters
import Vive.Core.IR.Program

/-! Declaration names are unique when the ordinary set scan succeeds.
    A dependency-order permutation of that list preserves named lookup. -/

namespace Vive.Core

theorem Check.unique_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List α) : Check.unique label xs = .ok () ↔ xs.Nodup := by
  unfold Check.unique
  rw [← allDistinct_iff]
  cases allDistinct xs <;> simp [pure,Except.pure]

variable {α : Type} {xs ys : List α} {name : α → String}

theorem findDecl?_member (hit : findDecl? xs name n = some x) : x ∈ xs ∧ name x = n := by
  rw [findDecl?_eq] at hit
  have eq := List.find?_some hit
  exact ⟨List.mem_of_find?_eq_some hit,eq_of_beq eq⟩

theorem findDecl?_named (unique : (xs.map name).Nodup) (hit : x ∈ xs) : findDecl? xs name (name x) = some x := by
  rw [findDecl?_eq]
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hit with rfl | here
    · simp
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp unique
    have diff : name y ≠ name x := fun eq => fresh (List.mem_map.mpr ⟨x,here,eq.symm⟩)
    simp [diff,ih more here]

theorem findDecl?_perm (same : xs.Perm ys) (unique : (xs.map name).Nodup) : findDecl? xs name = findDecl? ys name := by
  have unique' := (same.map name).nodup_iff.mp unique
  funext n
  cases a : findDecl? xs name n with
  | some x =>
    obtain ⟨hit,rfl⟩ := findDecl?_member a
    exact (findDecl?_named unique' (same.mem_iff.mp hit)).symm
  | none =>
    cases b : findDecl? ys name n with
    | none => rfl
    | some x =>
      obtain ⟨hit,rfl⟩ := findDecl?_member b
      rw [findDecl?_named unique (same.mem_iff.mpr hit)] at a
      contradiction

/-- An index built for repeated resolution agrees with the language's
    source-order lookup when the declarations have distinct names. -/
theorem indexed_findDecl? (unique : (xs.map name).Nodup) (n : String) :
    (Std.HashMap.ofList (xs.map fun x => (name x,x)))[n]? = findDecl? xs name n := by
  cases found : findDecl? xs name n with
  | none =>
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    simp [List.map_map,Function.comp_def]
    intro x member eq
    rw [← eq,findDecl?_named unique member] at found
    contradiction
  | some x =>
    obtain ⟨h,rfl⟩ := findDecl?_member found
    apply Std.HashMap.getElem?_ofList_of_mem (k := name x) (by simp)
    · simpa [List.Nodup,List.pairwise_map] using unique
    · exact List.mem_map.mpr ⟨x,h,rfl⟩

end Vive.Core
