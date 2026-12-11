-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Dependents

/-! Reverse reachability computes the least set containing the seeds
    and closed under the dependency edges. -/
namespace Vive.Core

open Dependents (predecessors)

private theorem predecessor_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    {a b : α} {edges : List (α × α)} :
    a ∈ (predecessors edges)[b]?.getD [] ↔ (a,b) ∈ edges := by
  induction edges with
  | nil => simp [predecessors]
  | cons pair rest ih =>
    obtain ⟨c,k⟩ := pair
    by_cases eq : k = b
    · subst k
      simpa [predecessors] using or_congr_right (a := a = c) ih
    · simpa [predecessors,Std.HashMap.getElem?_insert,eq,Ne.symm eq] using ih

theorem dependents_closed {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {edges : List (α × α)} {seeds found : List α}
    (solved : dependents edges seeds = .ok found) :
    seeds ⊆ found ∧ ∀ a b, (a,b) ∈ edges → b ∈ found → a ∈ found := by
  cases seeds with
  | nil =>
    simp [dependents] at solved
    simp [solved]
  | cons h t =>
    simp only [dependents,List.isEmpty_cons,Bool.false_eq_true,if_false] at solved
    obtain ⟨_,exactly,closed⟩ := Analysis.Reachable.reachableFromRoots_exact solved
    refine ⟨fun _ seed => (exactly _).mpr (.root seed),?_⟩
    intro a b edge reached
    obtain ⟨cs,hcs,all⟩ := closed b reached
    cases Except.ok.inj hcs
    exact all a (predecessor_iff.mpr edge)

/-- A caller outside the closure has no direct exclusion and every callee is outside it. -/
theorem unaffected_calls {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {a : α} {edges : List (α × α)} {seeds excluded : List α}
    (solved : dependents edges seeds = .ok excluded) (admitted : a ∉ excluded) :
    a ∉ seeds ∧ ∀ b, (a,b) ∈ edges → b ∉ excluded := by
  obtain ⟨roots,step⟩ := dependents_closed solved
  exact ⟨fun seed => admitted (roots seed),fun b edge => mt (step a b edge) admitted⟩

/-- All returned names follow from an original exclusion by walking
    backwards along declared edges. -/
theorem dependents_generated {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {edges : List (α × α)} {seeds found : List α} (run : dependents edges seeds = .ok found)
    (P : α → Prop) (roots : ∀ n ∈ seeds, P n)
    (closed : ∀ a b, (a,b) ∈ edges → P b → P a) : ∀ a ∈ found, P a := by
  intro a ha
  cases seeds with
  | nil => simp [dependents] at run; simp [run] at ha
  | cons s ss =>
    simp only [dependents,List.isEmpty_cons,Bool.false_eq_true,if_false] at run
    have path := ((Analysis.Reachable.reachableFromRoots_exact run).2.1 a).mp ha
    clear ha
    induction path with
    | root h => exact roots _ h
    | step _ edge mem ih => cases Except.ok.inj edge; exact closed _ _ (predecessor_iff.mp mem) ih

/-- The executable reverse walk succeeds and stays within every finite
    set containing the seeds and closed under the given dependencies. -/
theorem dependents_least {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {edges : List (α × α)} {seeds allowed : List α} (roots : seeds ⊆ allowed)
    (closed : ∀ a b, (a,b) ∈ edges → b ∈ allowed → a ∈ allowed) :
    ∃ found, dependents edges seeds = .ok found ∧ found ⊆ allowed := by
  cases seeds with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons s ss =>
    let next := fun b : α => Except.ok (ε := String) ((predecessors edges)[b]?.getD [])
    obtain ⟨found,run⟩ := (Analysis.Reachable.admits_iff_finite_solution
      (roots := s :: ss) (callees := next)).mpr ⟨allowed,roots,
        fun b hit => ⟨_,rfl,fun a ha => closed a b (predecessor_iff.mp ha) hit⟩⟩
    exact ⟨found,run,fun _ h => dependents_generated (edges := edges) (seeds := s :: ss)
      run (· ∈ allowed) (fun _ m => roots m) closed _ h⟩

theorem dependents_total {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α) : ∃ names, dependents edges seeds = .ok names := by
  obtain ⟨xs,ok,_⟩ := dependents_least (edges := edges) (seeds := seeds) (allowed := seeds ++ edges.map Prod.fst)
    (fun {_} m => List.mem_append_left _ m)
    (fun a b e _ => List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),e,rfl⟩))
  exact ⟨xs,ok⟩

end Vive.Core
