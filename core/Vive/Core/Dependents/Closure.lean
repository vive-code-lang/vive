-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Dependents

/-! Reverse reachability computes the least set containing the seeds
    and closed under the dependency edges. -/
namespace Vive.Core

open Dependents

theorem Dependents.predecessor_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    {a b : α} {edges : List (α × α)} :
    a ∈ (predecessors edges)[b]?.getD [] ↔ (a,b) ∈ edges := by
  simp [predecessors,Analysis.groupRows_mem,Prod.exists,and_comm,and_left_comm,and_assoc]

variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α]

private theorem ordered (edges : List (α × α)) (seeds : List α) :
    dependents edges seeds = Analysis.Reachable.reachableFromRoots seeds
      (fun b => .ok ((predecessors edges)[b]?.getD [])) := by
  cases seeds
  · exact (Analysis.Reachable.result_of_scan .finish).symm
  · rfl

theorem dependents_closed {edges : List (α × α)} {seeds found : List α}
    (solved : dependents edges seeds = .ok found) :
    seeds ⊆ found ∧ ∀ a b, (a,b) ∈ edges → b ∈ found → a ∈ found := by
  rw [ordered] at solved
  obtain ⟨_,exactly,closed⟩ := Analysis.Reachable.reachableFromRoots_exact solved
  refine ⟨fun _ seed => (exactly _).mpr (.root seed),?_⟩
  intro a b edge reached
  obtain ⟨cs,hcs,all⟩ := closed b reached
  cases Except.ok.inj hcs
  exact all a (predecessor_iff.mpr edge)

/-- A caller outside the closure has no direct exclusion and every callee is outside it. -/
theorem unaffected_calls {a : α} {edges : List (α × α)} {seeds excluded : List α}
    (solved : dependents edges seeds = .ok excluded) (admitted : a ∉ excluded) :
    a ∉ seeds ∧ ∀ b, (a,b) ∈ edges → b ∉ excluded := by
  obtain ⟨roots,step⟩ := dependents_closed solved
  exact ⟨fun seed => admitted (roots seed),fun b edge => mt (step a b edge) admitted⟩

/-- All returned names follow from an original exclusion by walking
    backwards along declared edges. -/
theorem dependents_generated {edges : List (α × α)} {seeds found : List α} (run : dependents edges seeds = .ok found)
    (P : α → Prop) (roots : ∀ n ∈ seeds, P n)
    (closed : ∀ a b, (a,b) ∈ edges → P b → P a) : ∀ a ∈ found, P a := by
  intro a ha
  rw [ordered] at run
  have path := ((Analysis.Reachable.reachableFromRoots_exact run).2.1 a).mp ha
  clear ha
  induction path with
  | root h => exact roots _ h
  | step _ edge mem ih => cases Except.ok.inj edge; exact closed _ _ (predecessor_iff.mp mem) ih

/-- The executable reverse walk succeeds and stays within every finite
    set containing the seeds and closed under the given dependencies. -/
theorem dependents_least
    {edges : List (α × α)} {seeds allowed : List α} (roots : seeds ⊆ allowed)
    (closed : ∀ a b, (a,b) ∈ edges → b ∈ allowed → a ∈ allowed) :
    ∃ found, dependents edges seeds = .ok found ∧ found ⊆ allowed := by
  let next := fun b : α => Except.ok (ε := String) ((predecessors edges)[b]?.getD [])
  obtain ⟨found,run⟩ := (Analysis.Reachable.admits_iff_finite_solution
    (roots := seeds) (callees := next)).mpr ⟨allowed,roots,
      fun b hit => ⟨_,rfl,fun a ha => closed a b (predecessor_iff.mp ha) hit⟩⟩
  have solved := (ordered edges seeds).trans run
  exact ⟨found,solved,fun _ h => dependents_generated solved (· ∈ allowed) (fun _ m => roots m) closed _ h⟩

theorem dependents_total (edges : List (α × α)) (seeds : List α) : ∃ names, dependents edges seeds = .ok names := by
  obtain ⟨xs,ok,_⟩ := dependents_least (edges := edges) (seeds := seeds) (allowed := seeds ++ edges.map Prod.fst)
    (fun {_} m => List.mem_append_left _ m)
    (fun a b e _ => List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),e,rfl⟩))
  exact ⟨xs,ok⟩

/-- The ordered and set-only readers visit exactly the same vertices. -/
theorem Dependents.members_iff
    {edges : List (α × α)} {seeds found : List α} (ok : dependents edges seeds = .ok found) (n : α) :
    n ∈ members edges seeds ↔ n ∈ found := by
  by_cases empty : seeds.isEmpty
  · simp [dependents,empty] at ok
    simp [members,empty,ok]
  rw [members,if_neg empty,Std.HashSet.mem_iff_contains,Analysis.Reachable.visit_exact]
  have prev {x y : α} : x ∈ Analysis.Reachable.Adjacency.next (predecessors edges) y ↔ (x,y) ∈ edges := by
    change x ∈ (predecessors edges).getD y [] ↔ _
    rw [Std.HashMap.getD_eq_getD_getElem?]
    exact predecessor_iff
  obtain ⟨roots,step⟩ := dependents_closed ok
  constructor
  · intro path
    induction path with
    | start seed => exact roots seed
    | follow _ edge ih => exact step _ _ (prev.mp edge) ih
  · exact dependents_generated ok _ (fun _ mem => .start mem)
      (fun _ _ e hit => .follow hit (prev.mpr e)) n

theorem Dependents.closed (edges : List (α × α)) (seeds : List α) :
    (∀ n ∈ seeds, n ∈ members edges seeds) ∧
      ∀ a b, (a,b) ∈ edges → b ∈ members edges seeds → a ∈ members edges seeds := by
  obtain ⟨_,ok⟩ := dependents_total edges seeds
  simpa only [members_iff ok] using dependents_closed ok

theorem Dependents.generated {P : α → Prop}
    {edges : List (α × α)} {seeds : List α} {n : α}
    (hit : n ∈ members edges seeds) (roots : ∀ a ∈ seeds, P a)
    (step : ∀ a b, (a,b) ∈ edges → P b → P a) : P n := by
  obtain ⟨_,ok⟩ := dependents_total edges seeds
  exact dependents_generated ok P roots step n ((members_iff ok n).mp hit)

end Vive.Core
