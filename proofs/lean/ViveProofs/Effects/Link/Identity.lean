-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Slots
import ViveProofs.Inference.Templates.Original

/-! From the names claimed by the reader, through the ordered linker
    and specialization queue, to the final function table. -/
namespace ViveProofs.Effects.Link
open Vive.Surface
open Inference.Persistence (original_of_name)
open Inference.Templates (checkPrepared_distinct)

/-- No two checked rows share a procedure key. -/
def DistinctFunctions (m : CheckedModule) := (m.functions.toList.map (·.decl.name.text)).Nodup

/-- A later insert for a distinct key cannot replace the row. The same
    argument applies to the signature table and the worker index. -/
theorem DistinctFunctions.table {α β : Type} {init : α} {value : β} {take : α → CheckedFunction → α} {read : α → Option β}
    (h : DistinctFunctions m) (hit : f ∈ m.functions) (store : ∀ s, read (take s f) = some value)
    (keep : ∀ s y, y.decl.name.text ≠ f.decl.name.text → read (take s y) = read s) :
    read (m.functions.foldl take init) = some value := by
  let key := fun (row : CheckedFunction) => row.decl.name.text
  have through (xs : List CheckedFunction) (none_ : key f ∉ xs.map key) (s : α) : read (xs.foldl take s) = read s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at none_
      rw [List.foldl_cons,ih none_.2,keep _ _ (Ne.symm none_.1)]
  have ins (xs : List CheckedFunction) (ok : (xs.map key).Nodup) (mem : f ∈ xs) (s : α) :
      read (xs.foldl take s) = some value := by
    induction xs generalizing s with
    | nil => cases mem
    | cons x xs ih =>
      obtain ⟨no,more⟩ := List.nodup_cons.mp ok
      rw [List.foldl_cons]
      rcases List.mem_cons.mp mem with rfl|rest
      · rw [through _ no,store]
      · exact ih more rest _
  rw [←Array.foldl_toList]
  exact ins _ h (Array.mem_toList.mpr hit) _

theorem DistinctFunctions.retain (h : DistinctFunctions a) (eq : SameBodies a b) : DistinctFunctions b := by
  have same := congrArg (fun xs : Array CheckedFunction => xs.toList.map (·.decl.name.text)) eq
  simp only [Array.toList_map,List.map_map,Function.comp_def,bodyView] at same
  unfold DistinctFunctions
  rw [←same]
  exact h

theorem distinct_functions (h : Admits units ext pub m) (names : DistinctNames (workNames (Elaboration.workList units))) :
    DistinctFunctions m := by
  obtain ⟨_,raw,_,run,effects,_,same⟩ := h
  apply DistinctFunctions.retain _ ((admitted_bodies effects).trans same.bodies)
  refine checkPrepared_distinct run ?_ names.unique
  intro w mem
  exact original_of_name (names.plain _ (List.mem_map.mpr ⟨w,Array.mem_toList.mpr mem,rfl⟩))

/-- A restored graph admitted by the frontend has distinct checked
    names, including the generated numeric instances. -/
theorem restored_distinct (restore_ : ModuleGraph.restore c docs = .ok g)
    (admit_ : Frontend.admit g provider opts = .ok front) : DistinctFunctions front.checked := by
  by_cases ordinary : front.operations = none
  · obtain ⟨_,_,expanded,linked,_,_,pipeline⟩ := prepared_units admit_ ordinary
    exact distinct_functions pipeline (linked_distinct (expanded_identifiers restore_ expanded) linked)
  simp [DistinctFunctions,(operations_empty admit_ ordinary).2]

end ViveProofs.Effects.Link
