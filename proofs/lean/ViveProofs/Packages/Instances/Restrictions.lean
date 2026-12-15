-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances
import Vive.Core.CallEffects.Paths

/-! Each supplied tuple has a separate call policy. Only requested
    tuples contribute local seeds and outgoing concrete edges. -/
namespace ViveProofs.Packages.Instances
open Vive.Core

def Violation (rs : List Record) (qs : List CheckedProc) (policy : CallPolicy) (name : String) : Prop :=
  ∃ q ∈ qs, q.decl.name = name ∧ ¬ CallPolicy.Satisfies q policy (CallPolicy.Storage.External rs)

/-- A path to a locally violating body through the supplied tuples.
    `Edge` substitutes type arguments and chooses the actual implementation. -/
inductive Denied (p : Checked) (policy : CallPolicy) (instances : List ProcInstance) : ProcInstance → Prop where
  | violation (member : i ∈ instances) (bad : Violation p.records p.procs policy i.name) :
      Denied p policy instances i
  | caller (member : i ∈ instances) (selected : Edge p i j) (bad : Denied p policy instances j) :
      Denied p policy instances i

theorem Denied.member (h : Denied p policy instances i) : i ∈ instances := by
  cases h <;> assumption

private theorem local_seeds {p : Checked} (stored : CallPolicy.native policy p = native)
    (run : CallPolicy.collectBodies policy native qs roots edges = .ok (seeds,graph)) :
    name ∈ seeds ↔ name ∈ roots ∨ Violation p.records qs policy name := by
  induction qs generalizing roots edges with
  | nil => cases run; simp [Violation]
  | cons q rest ih =>
    rw [CallPolicy.collectBodies_cons] at run
    obtain ⟨issue,read,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    rw [ih run]
    cases issue <;> simp [Violation,CallPolicy.local_iff stored read,eq_comm,or_assoc,or_left_comm,or_and_right,exists_or]

private def expand (p : Checked) (edges : List (ProcInstance × ProcInstance)) (i : ProcInstance) :
    Result (List (ProcInstance × ProcInstance)) := do
  let calls ← p.indexedCallees p.proceduresByName i
  return calls.foldl (fun acc k => (i,k)::acc) edges

private theorem expanded {instances : List ProcInstance} (run : instances.foldlM (expand p) init = .ok edges) :
    (i,j) ∈ edges ↔ (i,j) ∈ init ∨ (i ∈ instances ∧ Edge p i j) := by
  induction instances generalizing init with
  | nil => cases run; simp
  | cons a rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,added,run⟩ := Result.bind_ok run
    unfold expand at added
    obtain ⟨_,selected,added⟩ := Result.bind_ok added
    rw [indexed_targets] at selected
    rw [ih run,←Except.ok.inj added,CallPolicy.Methods.append_targets,targets_iff selected]
    by_cases eq : i = a
    · by_cases hit : Edge p a j <;> simp [eq,hit]
    · simp [eq]

theorem instanceEdges_iff (run : CallPolicy.instanceEdges p instances = .ok edges) :
    (i,j) ∈ edges ↔ i ∈ instances ∧ Edge p i j := by
  simpa using expanded (instances := instances) (init := []) (p := p) run

private theorem reachable (got : CallPolicy.instanceEdges p instances = .ok edges)
    (direct : ∀ name, name ∈ seeds ↔ Violation p.records p.procs policy name)
    (solved : dependents edges (instances.filter fun i => (Std.HashSet.ofList seeds).contains i.name) = .ok blocked) :
    i ∈ blocked ↔ Denied p policy instances i := by
  have roots (i : ProcInstance) :
      i ∈ (instances.filter fun i => (Std.HashSet.ofList seeds).contains i.name) ↔
        i ∈ instances ∧ Violation p.records p.procs policy i.name := by
    simp [Std.HashSet.contains_ofList,direct]
  constructor
  · apply dependents_generated solved (Denied p policy instances)
    · intro i m
      exact .violation ((roots i).mp m).1 ((roots i).mp m).2
    · intro a b edge denied
      exact .caller ((instanceEdges_iff got).mp edge).1 ((instanceEdges_iff got).mp edge).2 denied
  · intro denied
    induction denied with
    | violation member bad =>
      exact Classical.byContradiction (fun h => (unaffected_calls solved h).1 ((roots _).mpr ⟨member,bad⟩))
    | caller member selected _ ih =>
      exact Classical.byContradiction (fun h =>
        (unaffected_calls solved h).2 _ ((instanceEdges_iff got).mpr ⟨member,selected⟩) ih)

/-- Exact input order, including repeated requests, with a Boolean
    recording the path decision for each tuple. -/
theorem decisions {p : Checked} (issued : p.callRestrictions instances policy = .ok r) :
    ∃ answer : ProcInstance → Bool, (∀ i, answer i ↔ Denied p policy instances i) ∧
      r.instances = instances.map (fun i => (i,answer i)) ∧ r.selected = .ofList r.instances := by
  obtain ⟨_,stored,roots,graph,collected,_,run,index,_⟩ := Checked.restrictions_graph issued
  have direct (name) : name ∈ roots ↔ Violation p.records p.procs policy name := by
    simpa using local_seeds (name := name) stored collected
  unfold CallPolicy.decisions at run
  split at run
  · rename_i empty
    have nil := List.isEmpty_iff.mp empty
    refine ⟨fun _ => false,?_,?_,index⟩
    · intro i
      exact iff_of_false (by simp) (fun h => by simpa [nil] using h.member)
    · rw [←Except.ok.inj run,nil]
      rfl
  · simp only [pure_bind] at run
    obtain ⟨es,got,run⟩ := Result.bind_ok run
    let seeds := instances.filter fun i => (Std.HashSet.ofList roots).contains i.name
    refine ⟨(Dependents.members es seeds).contains,?_,(Except.ok.inj run).symm,index⟩
    intro i
    obtain ⟨_,solved⟩ := dependents_total es seeds
    exact Std.HashSet.mem_iff_contains.symm.trans ((Dependents.members_iff solved i).trans (reachable got direct solved))

private theorem lookup (instances : List ProcInstance) (answer : ProcInstance → Bool) (i : ProcInstance) :
    (Std.HashMap.ofList (instances.map (fun x => (x,answer x))))[i]? =
      if i ∈ instances then some (answer i) else none := by
  have aux (is_ : List ProcInstance) (acc : Std.HashMap ProcInstance Bool) :
      (acc.insertMany (is_.map (fun x => (x,answer x))))[i]? =
        if i ∈ is_ then some (answer i) else acc[i]? := by
    induction is_ generalizing acc with
    | nil => simp [Std.HashMap.insertMany_nil]
    | cons x xs ih =>
      rw [List.map_cons,Std.HashMap.insertMany_cons,ih,Std.HashMap.getElem?_insert]
      by_cases h : x = i
      · simp [h]
      · simp [h,Ne.symm h]
  cases instances with
  | nil => simp
  | cons x xs =>
    rw [List.map_cons,Std.HashMap.ofList_cons,aux,Std.HashMap.getElem?_insert]
    by_cases h : x = i
    · simp [h]
    · simp [h,Ne.symm h]

theorem table_entry {p : Checked} (issued : p.callRestrictions instances policy = .ok r) (i : ProcInstance) :
    r.selected[i]? = if i ∈ instances then some (r.contains i.name i.types) else none := by
  obtain ⟨answer,_,rows,index⟩ := decisions issued
  unfold CallRestrictions.contains
  rw [Std.HashMap.getD_eq_getD_getElem?,index,rows,lookup]
  split <;> rfl

/-- The actual call query chooses exactly the tuple's decision when
    supplied, falling back to the conservative name graph otherwise. -/
theorem contains_iff {p : Checked} (issued : p.callRestrictions instances policy = .ok r) (i : ProcInstance) :
    r.contains i.name i.types ↔ if i ∈ instances then Denied p policy instances i else policy.Excludes p i.name := by
  obtain ⟨answer,decide_,rows,index⟩ := decisions issued
  unfold CallRestrictions.contains
  rw [Std.HashMap.getD_eq_getD_getElem?,index,rows,lookup]
  split
  · exact decide_ i
  · simpa [Std.HashSet.mem_iff_contains] using Checked.restrictions_exact (name := i.name) issued

theorem Denied.path (h : Denied p policy instances i) :
    ∃ j, Needed p [i] j ∧ Violation p.records p.procs policy j.name := by
  induction h with
  | violation _ issue => exact ⟨_,.root (by simp),issue⟩
  | caller _ edge _ ih =>
    obtain ⟨j,path,bad⟩ := ih
    exact ⟨j,(Needed.call (.root (by simp)) edge).then_ path,bad⟩

private theorem back (available : Covers p [i] instances) (path : Needed p [i] j)
    (bad : Denied p policy instances j) : Denied p policy instances i := by
  induction path with
  | root atRoot => simpa [List.mem_singleton.mp atRoot] using bad
  | call prev edge ih => exact ih (.caller (available.needed prev) edge bad)

/-- For the complete selection used by instance preparation, a tuple
    is denied exactly when it can reach a violating declaration through
    the implementations chosen for its own type arguments. -/
theorem contains_needed_iff {p : Checked} (chosen : p.instancesFrom roots = .ok instances)
    (needed : Needed p roots i) (issued : p.callRestrictions instances policy = .ok r) :
    r.contains i.name i.types ↔ ∃ j, Needed p [i] j ∧ Violation p.records p.procs policy j.name := by
  have available := covers chosen
  have member := available.needed needed
  rw [contains_iff issued,if_pos member]
  constructor
  · exact Denied.path
  · rintro ⟨j,path,bad⟩
    have input : Covers p [i] instances :=
      ⟨fun k h => (List.mem_singleton.mp h) ▸ member,available.resolved,available.closed⟩
    exact back input path (.violation (input.needed path) bad)

end ViveProofs.Packages.Instances
