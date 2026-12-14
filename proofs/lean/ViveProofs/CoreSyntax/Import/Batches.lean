-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files

namespace ViveProofs.CoreSyntax.Import
open Vive.Source

def UnusedBy (graph : Array (List Nat)) (a b : List Nat) : Prop :=
  ∀ i ∈ b, ∀ j ∈ graph[i]!, j ∉ a

/-- The expansion batches partition the original component order without
    splitting a component. Within any single batch a later component never
    imports a vertex of an earlier one. -/
theorem ordered_batches : (importBatches graph groups).flatten = groups ∧
    ∀ rows ∈ importBatches graph groups, rows.Pairwise (UnusedBy graph) := by
  let Valid := fun rows : ImportComponents => rows.Pairwise (UnusedBy graph)
  have singleton (g : List Nat) : ∀ i ∈ [g].flatten, i ∈ Std.HashSet.ofList g := by
    simp [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  have aux : ∀ gs seen active done_, (∀ i ∈ (active : ImportComponents).flatten, i ∈ seen) →
      Valid active.reverse → (∀ r ∈ done_, Valid r) →
      (importBatches.go graph gs seen active done_).flatten = done_.reverse.flatten ++ active.reverse ++ gs ∧
      ∀ r ∈ importBatches.go graph gs seen active done_, Valid r := by
    intro gs
    induction gs with
    | nil =>
      intro seen active done_ _ valid kept
      simp only [importBatches.go,List.mem_reverse,List.forall_mem_cons]
      exact ⟨by simp,valid,kept⟩
    | cons g gs ih =>
      intro seen active done_ indexed valid kept
      rw [importBatches.go]
      split
      · simpa using ih (.ofList g) [g] (active.reverse :: done_) (singleton g)
          (by simp [Valid]) (by rw [List.forall_mem_cons]; exact ⟨valid,kept⟩)
      · rename_i misses
        have lookup : ∀ i ∈ (g :: active).flatten, i ∈ seen.insertMany g := by
          intro i hit
          rw [Std.HashSet.mem_insertMany_list]
          simpa using (List.mem_append.mp hit).symm.imp (indexed i) id
        have safe : Valid (g :: active).reverse := by
          simp only [Valid,List.reverse_cons,List.pairwise_append,List.pairwise_singleton,
            true_and,List.mem_reverse,List.mem_singleton]
          refine ⟨valid,?_⟩
          rintro earlier present _ rfl i inside j needs local_
          exact misses (List.any_eq_true.mpr ⟨i,inside,List.any_eq_true.mpr
            ⟨j,needs,Std.HashSet.mem_iff_contains.mp (indexed j (List.mem_flatten.mpr ⟨_,present,local_⟩))⟩⟩)
        simpa using ih (seen.insertMany g) (g :: active) done_ lookup safe kept
  cases groups with
  | nil => simp [importBatches]
  | cons g gs => simpa [importBatches,Valid] using aux gs (.ofList g) [g] [] (singleton g) (by simp [Valid]) (by simp)

/-- Re-exports inside a batch keep exactly the order chosen by the import plan. -/
theorem forwarding (p : ImportPlan) (groups : List (List String)) (batch : String) :
    let ids := Std.HashMap.ofList (groups.flatMap fun g => g.map fun file => (file,g.head!))
    ((p.byBatch groups).getD batch {}).forwarding.toList =
      p.forwarding.toList.filter fun item => ids.getD item.1 item.1 == batch := by
  let ids := Std.HashMap.ofList (groups.flatMap fun g => g.map fun file => (file,g.head!))
  let add := fun (m : Std.HashMap String ImportPlan) (item : String × Selection) =>
    m.alter (ids.getD item.1 item.1) fun old => some {forwarding := (old.getD {}).forwarding.push item}
  have filter_ (xs : List (String × Selection)) (init : Std.HashMap String ImportPlan) :
      ((xs.foldl add init).getD batch {}).forwarding.toList =
        (init.getD batch {}).forwarding.toList ++ xs.filter (fun item => ids.getD item.1 item.1 == batch) := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      dsimp only [add]
      rw [Std.HashMap.getD_alter]
      by_cases in_ : ids.getD x.1 x.1 = batch
      · simp [in_,←Std.HashMap.getD_eq_getD_getElem?,List.append_assoc]
      · simp [in_]
  unfold ImportPlan.byBatch
  split
  · rename_i empty
    simp [Array.isEmpty_iff.mp empty]
  · rw [←Array.foldl_toList]
    simpa [ids,add] using filter_ p.forwarding.toList {}

private theorem fold_eq {xs : List α} {a b : β → α → β}
    (same : ∀ x ∈ xs, ∀ acc, a acc x = b acc x) (init : β) : xs.foldl a init = xs.foldl b init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,same x (.head _) init]
    exact ih (fun y hit => same y (.tail _ hit)) _

/-- Changing unrelated publications cannot alter a file's resolved names. -/
theorem same_scope (s : ImportScope) (a b : ExportIndex)
    (aliases : ∀ p ∈ s.qualifiers.toList, a.getD p.2 {} = b.getD p.2 {})
    (selected : ∀ d ∈ s.selected.toList, a.getD d.source {} = b.getD d.source {}) :
    s.names a initial own direct entry = s.names b initial own direct entry := by
  have bound : s.bind a initial = s.bind b initial := by
    unfold ImportScope.bind
    simp only [Std.HashMap.fold_eq_foldl_toList,←Array.foldl_toList]
    apply Eq.trans (fold_eq (b:=fun acc d => acc.select (b.getD d.source {}) d.name d.local_) ?_ _)
    · congr 1
      apply fold_eq
      intro p hit acc
      simp [QualifiedImports.add,aliases p hit]
    · intro d hit acc
      rw [selected d hit]
  unfold ImportScope.names
  rw [bound]

end ViveProofs.CoreSyntax.Import
