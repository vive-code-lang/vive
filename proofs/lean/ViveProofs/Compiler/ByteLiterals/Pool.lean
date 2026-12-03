-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals

/-! The literal pool stores each distinct byte array once. Region indices
    are stable as later declarations add more literals. -/
namespace ViveProofs.Compiler.ByteLiterals
open Vive.Core

abbrev Payload := Array UInt8
abbrev Pool := Array Payload

/-- Register each distinct payload in order of first occurrence. -/
def register (pool : Pool) (x : Payload) : Pool := if x ∈ pool then pool else pool.push x

def collect (pool : Pool) (xs : List Payload) : Pool := xs.foldl register pool

@[simp] theorem collect_nil : collect pool [] = pool := rfl
@[simp] theorem collect_cons : collect pool (x :: xs) = collect (register pool x) xs := rfl
@[simp] theorem collect_append : collect pool (xs ++ ys) = collect (collect pool xs) ys := List.foldl_append

@[simp] theorem mem_register : x ∈ register pool y ↔ x ∈ pool ∨ x = y := by
  unfold register
  split
  · rename_i present
    exact ⟨Or.inl, fun h => h.elim id (fun eq => eq ▸ present)⟩
  · exact Array.mem_push

@[simp] theorem mem_collect : x ∈ collect pool xs ↔ x ∈ pool ∨ x ∈ xs := by
  induction xs generalizing pool with
  | nil => simp
  | cons a as ih => simp [ih, or_assoc]

theorem collect_unique (h : pool.toList.Nodup) : (collect pool xs).toList.Nodup := by
  induction xs generalizing pool with
  | nil => exact h
  | cons x tail ih =>
    rw [collect_cons]
    apply ih
    unfold register
    split
    · exact h
    · rename_i absent
      rw [Array.push_eq_append_singleton]
      simp only [Array.toList_append, List.Nodup, List.pairwise_append]
      refine ⟨h, by simp, ?_⟩
      simp
      exact fun y m eq => absent (eq ▸ m)

theorem indexed {pool : Pool} (h : x ∈ pool) : pool[pool.idxOf x]? = some x := by
  have found : pool.findIdx? (· == x) = some (pool.idxOf x) :=
    Array.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨Array.idxOf_lt_length h,rfl⟩
  obtain ⟨live, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  rw [Array.getElem?_eq_getElem live, beq_iff_eq.mp same]

theorem register_index (pool : Pool) (x : Payload) : (register pool x).idxOf x = pool.idxOf x := by
  unfold register
  split
  · rfl
  · rename_i absent
    rw [Array.push_eq_append_singleton, Array.idxOf_append, if_neg absent, Array.idxOf_eq_size absent]
    simp [Array.idxOf, Array.findIdx]

theorem collect_index {pool : Pool} (h : x ∈ pool) : (collect pool xs).idxOf x = pool.idxOf x := by
  induction xs generalizing pool with
  | nil => rfl
  | cons a as ih =>
    rw [collect_cons, ih (mem_register.mpr (.inl h))]
    unfold register
    split
    · rfl
    · rw [Array.push_eq_append_singleton, Array.idxOf_append, if_pos h]

/-- A region assigned to an item is stable under later registrations. -/
def Stable (values : α → List Payload) (reindex : Pool → α → α) :=
  ∀ (x : α) (pool : Pool) (more : List Payload),
    (∀ value ∈ values x, value ∈ pool) → reindex (collect pool more) x = reindex pool x

/-- When each item registers its literals and emits one descriptor,
    the loop computes the final pool in source order. The resulting
    descriptors match indexing all the items in that final pool. -/
theorem batch {α : Type} {values : α → List Payload} {reindex : Pool → α → α}
    (stable : Stable values reindex) (items : List α) (pool : Pool) (saved : Array α)
    (step : α → MProd Pool (Array α) → Id (ForInStep (MProd Pool (Array α))))
    (run : ∀ item state, let next := collect state.fst (values item)
      step item state = .yield ⟨next, state.snd.push (reindex next item)⟩) :
    forIn items ⟨pool,saved⟩ step =
      let final := collect pool (items.flatMap values)
      ⟨final, saved ++ (items.map (reindex final)).toArray⟩ := by
  induction items generalizing pool saved with
  | nil => simp
  | cons x xs ih =>
    let next := collect pool (values x)
    let final := collect next (xs.flatMap values)
    have same : reindex final x = reindex next x :=
      stable x next _ (fun _ h => mem_collect.mpr (.inr h))
    dsimp only at run
    rw [List.forIn_cons, run, List.flatMap_cons, collect_append]
    change forIn xs ⟨next,saved.push (reindex next x)⟩ step = ⟨final,saved ++ ((x :: xs).map (reindex final)).toArray⟩
    rw [ih, List.map_cons, same, List.toArray_cons, ←Array.append_assoc, Array.append_singleton]

end ViveProofs.Compiler.ByteLiterals
