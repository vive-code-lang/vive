-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Methods.Promises
import Vive.Analysis.Reachable

/-! Which checked bodies inherit a deadlock-freedom obligation after linking. -/
namespace ViveProofs.CoreSyntax.Policy.Inheritance
open Vive.Core Methods
open Vive.Analysis.Reachable

/-- Follow the exact, receiver and family implementations of the first matching row. -/
def targets (p : Checked) (name : String) : Result (List String) :=
  .ok (((p.methods.lookup name).map ProcedureBindings.implementations).getD [])

abbrev Required (p : Checked) := Reach (promiseRoots p) (targets p)

theorem root_iff (p : Checked) (name : String) :
    name ∈ promiseRoots p ↔ ∃ q ∈ p.procs, q.decl.name = name ∧ q.decl.deadlockFree := by
  simp [promiseRoots, and_comm]

private theorem closure_exact (p : Checked) :
    ∃ names, extendFromRoots (promiseRoots p) (targets p) {} = .ok names ∧
      ∀ name, names.contains name ↔ Required p name := by
  let bound := promiseRoots p ++ p.methods.flatMap (·.2.implementations)
  have complete : ∃ found, reachableFromRoots (promiseRoots p) (targets p) = .ok found := by
    apply admits_iff_finite_solution.mpr
    refine ⟨bound, fun _ root => List.mem_append_left _ root, fun name _ => ?_⟩
    cases h : p.methods.lookup name with
    | none => exact ⟨[], by simp [targets, h], by simp⟩
    | some row =>
      obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp h
      have mem : (name,row) ∈ p.methods := by simp [eq]
      exact ⟨row.implementations, by simp [targets, h], fun _ impl =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,impl⟩)⟩
  obtain ⟨found,ran⟩ := complete
  obtain ⟨out,ok,match_⟩ := foldFromRoots_of_order (inspect := id) (getCalls := targets p)
    (add := fun _ _ => ()) (start := ()) ran
  refine ⟨out.members, ?_, fun name => ?_⟩
  · change (foldFromRoots (promiseRoots p) id (targets p) (fun _ _ => ()) () >>= _) = _
    rw [ok]; rfl
  rw [match_.1 name, List.contains_iff_mem]
  exact (reachableFromRoots_exact ran).2.1 name

private theorem only_roots (empty : p.methods = [] ∨ promiseRoots p = [])
    (h : Required p name) : name ∈ promiseRoots p := by
  induction h with
  | root seed => exact seed
  | step _ read member ih =>
    rcases empty with methods | roots
    · simp [targets,methods] at read
      cases read; simp at member
    · simp [roots] at ih

/-- A procedure name carries the obligation after registration exactly when it
    is present and reachable from a declared promise by implementation edges. -/
theorem inherited_iff (p : Checked) (name : String) :
    name ∈ promiseRoots (inheritPromises p) ↔
      (∃ q ∈ p.procs, q.decl.name = name) ∧ Required p name := by
  by_cases empty : p.methods = [] ∨ promiseRoots p = []
  · have skip : promiseClosure p = none := by
      rcases empty with methods | roots <;> simp [promiseClosure, *]
    rw [inheritPromises, skip]
    constructor
    · intro seed
      obtain ⟨q,mem,eq,_⟩ := (root_iff _ _).mp seed
      exact ⟨⟨q,mem,eq⟩, .root seed⟩
    · exact fun h => only_roots empty h.2
  obtain ⟨names,run,marks⟩ := closure_exact p
  have found : promiseClosure p = some names := by
    simp only [not_or] at empty
    unfold promiseClosure
    simp only [List.isEmpty_iff, empty.1, empty.2, ↓reduceIte]
    change (extendFromRoots (promiseRoots p) (targets p) {}).toOption = _
    rw [run]; rfl
  rw [root_iff, inheritPromises, found]
  constructor
  · rintro ⟨q,mem,eq,flag⟩
    obtain ⟨old,was,same⟩ := List.mem_map.mp mem
    split at same
    · rename_i yes
      cases same; cases eq
      exact ⟨⟨old,was,rfl⟩, (marks _).mp yes⟩
    · subst q
      exact ⟨⟨old,was,eq⟩, .root ((root_iff _ _).mpr ⟨old,was,eq,flag⟩)⟩
  · rintro ⟨⟨q,mem,rfl⟩,reach⟩
    have yes := (marks _).mpr reach
    exact ⟨{q with decl := {q.decl with deadlockFree := true}},
      List.mem_map.mpr ⟨q,mem,by simp [yes]⟩, rfl, rfl⟩

end ViveProofs.CoreSyntax.Policy.Inheritance
