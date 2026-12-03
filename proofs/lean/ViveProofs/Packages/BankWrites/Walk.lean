-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BankEffects
import ViveProofs.Packages.Enumeration

/-! The bank analysis traverses forwarding edges from all demanded
    formal positions, then propagates conflicts backwards. Its result
    is the least set of such positions with a path to a conflict. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects Vive.Analysis.Reachable

abbrev Outgoing := Formal → Option (List Formal)

def Forward (next : Outgoing) (i j : Formal) := j ∈ (next i).getD []

inductive Conflict (next : Outgoing) : Formal → Prop where
  | direct (blocked : next k = none) : Conflict next k
  | forwarded (step : Forward next k j) (inner : Conflict next j) : Conflict next k

def Children (next : Outgoing) (k : Formal) : Result (List Formal) := .ok ((next k).getD [])

def Reached (roots : List Formal) (next : Outgoing) := Reach roots (Children next)

private def expand (roots : List Formal) (next : Outgoing) :=
  foldFromRoots roots (fun k => (k,next k)) (fun row => .ok (row.2.getD [])) UsesGraph.add {}

private structure Collected (next : Outgoing) (found : List Formal) (g : UsesGraph) : Prop where
  stopped : ∀ k, k ∈ g.conflicts ↔ k ∈ found ∧ next k = none
  forwarded : ∀ k j, (k,j) ∈ g.edges ↔ k ∈ found ∧ Forward next k j

private theorem pairs (ts : List Formal) (prev : List (Formal × Formal)) (root x y : Formal) :
    (x,y) ∈ ts.foldl (fun es t => (root,t)::es) prev ↔ (x,y) ∈ prev ∨ x = root ∧ y ∈ ts := by
  induction ts generalizing prev with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,ih,List.mem_cons,Prod.mk.injEq,and_or_left]
    simp only [or_assoc,or_left_comm]

private theorem Collected.add (h : Collected next seen g) (k : Formal) :
    Collected next (seen ++ [k]) (g.add (k,next k)) := by
  constructor
  · intro n
    by_cases same : n=k
    · subst n
      cases t : next k <;> simp [UsesGraph.add,h.stopped,t]
    cases t : next k <;> simp [UsesGraph.add,h.stopped,same]
  · intro n c
    by_cases same : n=k
    · subst n
      cases t : next k <;> simp [UsesGraph.add,h.forwarded,pairs,Forward,t]
    cases t : next k <;> simp [UsesGraph.add,h.forwarded,pairs,same,Ne.symm same]

private theorem collected (next : Outgoing) (seen : List Formal) :
    Collected next seen ((seen.map fun k => (k,next k)).foldl UsesGraph.add {}) := by
  induction seen using fromLast with
  | nil => constructor <;> simp
  | append_singleton xs x ih => simpa using ih.add x

private theorem graph (hit : expand roots next = .ok out) :
    ∃ seen, reachableFromRoots roots (Children next) = .ok seen ∧ Collected next seen out.value := by
  obtain ⟨seen,ran,_,eq⟩ := foldFromRoots_order hit
  exact ⟨seen,ran,by rw [eq]; exact collected next seen⟩

private theorem propagate (ran : reachableFromRoots roots (Children next) = .ok seen) (rows : Collected next seen g) :
    ∃ keys, dependents g.edges g.conflicts = .ok keys ∧ ∀ i, i ∈ keys ↔ Reached roots next i ∧ Conflict next i := by
  classical
  let allowed := seen.filter fun i => decide (Conflict next i)
  have hit k : k ∈ allowed ↔ k ∈ seen ∧ Conflict next k := by simp [allowed]
  obtain ⟨_,reached,_⟩ := reachableFromRoots_exact ran
  have base : g.conflicts ⊆ allowed := by
    intro k val
    obtain ⟨m,end_⟩ := (rows.stopped _).mp val
    exact (hit _).mpr ⟨m,.direct end_⟩
  have step : ∀ k j, (k,j) ∈ g.edges → j ∈ allowed → k ∈ allowed := by
    intro k j e yes
    obtain ⟨m,via⟩ := (rows.forwarded _ _).mp e
    exact (hit _).mpr ⟨m,.forwarded via ((hit _).mp yes).2⟩
  obtain ⟨list,done,subset⟩ := dependents_least base step
  refine ⟨list,done,fun i => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨s,c⟩ := (hit _).mp (subset m)
    exact ⟨(reached _).mp s,c⟩
  · rintro ⟨reports,error⟩
    induction error with
    | @direct k b =>
      by_cases inside : k ∈ list
      · exact inside
      exact ((unaffected_calls done inside).1 ((rows.stopped _).mpr ⟨(reached _).mpr reports,b⟩)).elim
    | @forwarded k _ e _ ih =>
      by_cases inside : k ∈ list
      · exact inside
      have seen_ := (rows.forwarded _ _).mpr ⟨(reached _).mpr reports,e⟩
      exact ((unaffected_calls done inside).2 _ seen_ (ih (.step reports rfl e))).elim

theorem affected_iff (hit : affected roots next = .ok keys) :
    i ∈ keys ↔ Reached roots next i ∧ Conflict next i := by
  obtain ⟨g,ok,used⟩ := Result.bind_ok hit
  obtain ⟨_,ran,rows⟩ := graph ok
  obtain ⟨_,done,yes⟩ := propagate ran rows
  cases Except.ok.inj (done.symm.trans used)
  exact yes i

def Finite (roots : List Formal) (next : Outgoing) :=
  ∃ available : List Formal, roots ⊆ available ∧ ∀ k ∈ available, ∀ c, Forward next k c → c ∈ available

theorem affected_ok (roots : List Formal) (next : Outgoing) :
    (∃ keys, affected roots next = .ok keys) ↔ Finite roots next := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨g,ok,_⟩ := Result.bind_ok hit
    obtain ⟨_,ran,_⟩ := graph ok
    obtain ⟨all,seeds,closed⟩ := admits_iff_finite_solution.mp ⟨_,ran⟩
    refine ⟨all,fun {_} m => seeds _ m,?_⟩
    intro k m c v
    obtain ⟨_,read,all⟩ := closed k m
    cases Except.ok.inj read
    exact all _ v
  · rintro ⟨all,seeds,closed⟩
    obtain ⟨seen,ran⟩ := (admits_iff_finite_solution (callees := Children next)).mpr
      ⟨all,fun _ h => seeds h,fun k m => ⟨_,rfl,closed k m⟩⟩
    obtain ⟨out,ex,_,value⟩ := foldFromRoots_of_order (inspect := fun k => (k,next k))
      (getCalls := fun row => .ok (row.2.getD [])) (add := UsesGraph.add) (start := {}) ran
    obtain ⟨keys,done,_⟩ := propagate ran (g := out.value) (by rw [value]; exact collected next seen)
    refine ⟨keys,?_⟩
    unfold affected
    rw [ex]
    exact done

end ViveProofs.Packages.BankWrites
