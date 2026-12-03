-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.CallPlan.Expansion
import ViveProofs.Cost.CallPlan.Space

/-! Exact cycle, expansion-limit and single-use leaf decisions of the call planner. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

theorem postorder {g : Calls} (acyclic : (analyze g entry).recursive = false) :
    Postorder g (analyze g entry).order.toList := (reports acyclic).1

theorem estimate {g : Calls} (acyclic : (analyze g entry).recursive = false) (where_ : Reaches g entry name) :
    ∃ n, Expansion g name n ∧ (analyze g entry).counts[name]? = some (min cap n) := by
  have found := (reachable g entry name).mpr where_
  obtain ⟨k,hit⟩ := ((inventory g entry).1.2.1 name).mp found
  obtain ⟨_,n,size,eq⟩ := (reports acyclic).2 _ _ hit (Nat.succ_pos _)
  exact ⟨n,size,hit.trans (congrArg some eq)⟩

theorem recursive_iff (g : Calls) (entry) : (analyze g entry).recursive ↔ Cyclic g entry := by
  refine ⟨recursive_cycle,fun cycle => ?_⟩
  cases h : (analyze g entry).recursive
  · obtain ⟨_,body,_⟩ := estimate h .root
    exact (body.acyclic cycle).elim
  rfl

theorem finite_iff (g : Calls) (entry) : (analyze g entry).recursive = false ↔ ∃ n, Expansion g entry n := by
  constructor
  · intro h
    obtain ⟨n,body,_⟩ := estimate h .root
    exact ⟨n,body⟩
  rintro ⟨n,body⟩
  exact Bool.eq_false_iff.mpr (fun h => body.acyclic (recursive_cycle h))

theorem capped {g : Calls} (size : Expansion g entry n) : (analyze g entry).counts[entry]? = some (min cap n) := by
  obtain ⟨_,other,eq⟩ := estimate ((finite_iff g entry).mpr ⟨n,size⟩) .root
  rwa [other.unique size] at eq

/-- The constant used for a missing lookup never affects the root. -/
theorem inline_iff (g : Calls) (entry) (fallback) :
    (analyze g entry).counts.getD entry fallback ≤ expansions ↔ ∃ n, Expansion g entry n ∧ n ≤ expansions := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  constructor
  · intro fits
    cases e : (analyze g entry).recursive
    · obtain ⟨n,tree,eq⟩ := estimate e .root
      rw [eq,Option.getD_some] at fits
      exact ⟨n,tree,by unfold cap at fits; omega⟩
    rw [recursive_count e,Option.getD_some] at fits
    unfold cap at fits; omega
  rintro ⟨n,tree,small⟩
  rw [capped tree,Option.getD_some]
  omega

/-- A helper folds when it appears once across the reached bodies
    and has no internal call of its own. -/
theorem fold_leaf {g : Calls} (simple : (analyze g entry).recursive = false) (n) :
    (analyze g entry).foldLeaf n ↔ Reaches g entry n ∧ children g n = [] ∧
      Worklist.weight (multiplicity g n) (analyze g entry).order.toList = 1 := by
  simp only [Reachability.foldLeaf,Bool.and_eq_true,beq_iff_eq,←use_count]
  constructor
  · rintro ⟨used_,once⟩
    have mem : n ∈ (analyze g entry).order.toList := by
      apply Decidable.byContradiction
      intro gone
      have miss := uncharged gone
      change uses (analyze g entry) n = 1 at used_
      omega
    have at_ := (reachable g entry n).mp mem
    obtain ⟨k,tree,h⟩ := estimate simple at_
    rw [Std.HashMap.getD_eq_getD_getElem?,h,Option.getD_some] at once
    have big : 1 < cap := by decide
    exact ⟨at_,tree.one.mp (by omega),used_⟩
  rintro ⟨at_,leaf,used_⟩
  obtain ⟨k,tree,h⟩ := estimate simple at_
  exact ⟨used_,by rw [Std.HashMap.getD_eq_getD_getElem?,h,tree.one.mpr leaf]; rfl⟩

end ViveProofs.Cost.CallPlan
