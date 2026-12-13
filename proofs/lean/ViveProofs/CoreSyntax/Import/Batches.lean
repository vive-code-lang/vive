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

end ViveProofs.CoreSyntax.Import
