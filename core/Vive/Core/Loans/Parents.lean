-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.State

/-! A read join retains the union of its lenders. Opening a product
    retains the parents of the original home. Both use frame order. -/
namespace Vive.Core

namespace LoanParents

/-- Strict increases and an in-bounds final parent imply valid, unique indices. -/
def canonical (n : Nat) (xs : @& List Nat) : Bool :=
  match xs with
  | [] => true
  | [x] => x < n
  | x :: tail@(y :: _) => x < y && canonical n tail

theorem canonical_spec (ok : canonical n xs) :
    xs.Pairwise (· < ·) ∧ ∀ i ∈ xs, i < n := by
  fun_induction canonical <;> simp [canonical] at ok ⊢
  · exact ok
  · rename_i x y ys ih
    obtain ⟨asc,bound⟩ := ih ok.2
    have below i (h : i ∈ ys) := Nat.lt_trans ok.1 (List.rel_of_pairwise_cons asc h)
    have within := Nat.lt_trans ok.1 (bound y List.mem_cons_self)
    simp_all

/-- Merge increasing parent lists, collecting the output prefix in reverse. -/
def merge (xs ys seen : List Nat) : List Nat :=
  match xs, ys with
  | [], ys => seen.reverseAux ys
  | xs, [] => seen.reverseAux xs
  | left@(x :: xs), right@(y :: ys) =>
    if x == y then merge xs ys (x :: seen)
    else if x < y then merge xs right (x :: seen)
    else merge left ys (y :: seen)
termination_by xs.length + ys.length

theorem mem_merge (xs ys seen : List Nat) :
    i ∈ merge xs ys seen ↔ i ∈ seen ∨ i ∈ xs ∨ i ∈ ys := by
  fun_induction merge <;> rw [merge] <;> (try simp_all only [↓reduceIte]) <;>
    simp_all [or_assoc, or_left_comm, or_comm]

end LoanParents

/-- Earlier joins already carry increasing parent lists. Combine them in
    order, sharing the remaining suffix. Declared alternatives can arrive
    in any order, so collect and sort them if needed. -/
def SlotState.orderedParents (size : Nat) (parents : List Nat) (incoming : List Nat := []) : List Nat :=
  if LoanParents.canonical size parents && LoanParents.canonical size incoming then
    LoanParents.merge parents incoming []
  else ((Std.HashSet.ofList (parents ++ incoming)).toList.filter (· < size)).mergeSort

theorem SlotState.mem_orderedParents :
    i ∈ orderedParents size ps qs ↔ (i ∈ ps ∨ i ∈ qs) ∧ i < size := by
  unfold orderedParents
  split
  · rename_i ordered
    obtain ⟨xs, ys⟩ := Bool.and_eq_true_iff.mp ordered
    rw [LoanParents.mem_merge]
    simp only [List.not_mem_nil, false_or]
    exact ⟨fun h => ⟨h, h.elim ((LoanParents.canonical_spec xs).2 i)
      ((LoanParents.canonical_spec ys).2 i)⟩, And.left⟩
  · simp [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, Std.HashSet.contains_ofList]

/-- Both incoming states must be live read loans. Slot order gives their
    union a canonical representation independent of predecessor order. -/
def SlotState.joinReads? (left right : SlotState) (size : Nat) : Option SlotState :=
  if left.isRead && right.isRead then
    match orderedParents size left.parents right.parents with
    | [] => none
    | first :: rest => some (fromOrigins first rest)
  else none

private theorem SlotState.fromOrigins_retains (first : Nat) (rest : List Nat) :
    (fromOrigins first rest).retains i = true ↔ i ∈ first :: rest := by
  cases rest <;> simp [fromOrigins, LoanOrigin.choices, retains, or_assoc]

/-- At a merge, exactly the live immediate parents from both predecessor
    states remain protected. The slot table bounds every valid parent index. -/
theorem SlotState.joinReads_retains (merged : joinReads? left right size = some joined)
    (valid : i < size) : joined.retains i = true ↔ left.retains i = true ∨ right.retains i = true := by
  unfold joinReads? at merged
  split at merged <;> try contradiction
  cases ordered : orderedParents size left.parents right.parents <;> rw [ordered] at merged
  · contradiction
  rw [← Option.some.inj merged,fromOrigins_retains,← ordered]
  simp [mem_orderedParents,valid,mem_parents]

end Vive.Core
