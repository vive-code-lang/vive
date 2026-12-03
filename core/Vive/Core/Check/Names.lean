-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Parameters
import Vive.Core.IR.Program

/-! Declaration names are unique when the ordinary set scan succeeds.
    A dependency-order permutation of that list preserves named lookup. -/

namespace Vive

section

variable {α : Type} [BEq α] [Hashable α]

private abbrev Scan (α : Type) [BEq α] [Hashable α] := MProd (Option Bool) (Std.HashSet α)

private def step (x : α) (s : Scan α) : Id (ForInStep (Scan α)) :=
  if s.2.contains x then .done ⟨some false,s.2⟩ else .yield ⟨none,s.2.insert x⟩

private def test (xs : List α) (seen : Std.HashSet α) :=
  match (forIn xs ⟨none,seen⟩ step).run.1 with
  | none => true
  | some b => b

private theorem test_cons (x : α) (xs : List α) (seen : Std.HashSet α) :
    test (x::xs) seen = if seen.contains x then false else test xs (seen.insert x) := by
  unfold test
  rw [List.forIn_cons]
  cases eq : seen.contains x <;> simp [step,eq,Id.run,bind,pure]

variable [LawfulBEq α] [LawfulHashable α]

private theorem scan (xs : List α) (seen : Std.HashSet α) :
    test xs seen ↔ xs.Nodup ∧ ∀ x ∈ xs, seen.contains x = false := by
  induction xs generalizing seen with
  | nil => simp [test,Id.run]
  | cons x xs ih =>
    rw [test_cons]
    by_cases hit : seen.contains x
    · simp [hit]
    simp only [if_neg hit,ih,List.nodup_cons,Std.HashSet.contains_insert,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
    constructor
    · rintro ⟨unique,free⟩
      refine ⟨⟨fun h => (free x h).1 rfl,unique⟩,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl | h
      · exact Bool.eq_false_iff.mpr hit
      exact (free y h).2
    · rintro ⟨⟨fresh,unique⟩,free⟩
      exact ⟨unique,fun y h => ⟨fun eq => fresh (eq ▸ h),free y (List.mem_cons_of_mem _ h)⟩⟩

theorem allDistinct_iff (xs : List α) : allDistinct xs ↔ xs.Nodup := by
  unfold allDistinct
  split
  · simp
  · simp
  change test xs {} ↔ _
  simp [scan]

end

namespace Core

theorem Check.unique_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List α) : Check.unique label xs = .ok () ↔ xs.Nodup := by
  unfold Check.unique
  rw [← allDistinct_iff]
  cases allDistinct xs <;> simp [pure,Except.pure]

theorem findDecl?_eq (xs : List α) (name : α → String) (n : String) :
    findDecl? xs name n = xs.find? (fun x => name x == n) :=
  List.findM?_id _ _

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

end Core
end Vive
