-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Dependents.Closure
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
    i ∈ Dependents.members g.edges g.conflicts ↔ Reached roots next i ∧ Conflict next i := by
  obtain ⟨_,reached,_⟩ := reachableFromRoots_exact ran
  obtain ⟨start,step⟩ := Dependents.closed g.edges g.conflicts
  constructor
  · intro hit
    refine Dependents.generated (P := fun k => Reached roots next k ∧ Conflict next k) hit ?_ ?_
    · intro k val
      obtain ⟨m,end_⟩ := (rows.stopped _).mp val
      exact ⟨(reached _).mp m,.direct end_⟩
    · intro k j e child
      obtain ⟨m,via⟩ := (rows.forwarded _ _).mp e
      exact ⟨(reached _).mp m,.forwarded via child.2⟩
  · rintro ⟨reports,error⟩
    induction error with
    | @direct k b =>
      exact start _ ((rows.stopped k).mpr ⟨(reached _).mpr reports,b⟩)
    | @forwarded k _ e _ ih =>
      have edge := (rows.forwarded k _).mpr ⟨(reached _).mpr reports,e⟩
      exact step _ _ edge (ih (.step reports rfl e))

theorem affected_iff (hit : affected roots next = .ok keys) :
    i ∈ keys ↔ Reached roots next i ∧ Conflict next i := by
  obtain ⟨g,ok,used⟩ := Result.bind_ok hit
  obtain ⟨_,ran,rows⟩ := graph ok
  cases Except.ok.inj used
  exact propagate ran rows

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
    obtain ⟨out,ex,_⟩ := foldFromRoots_of_order (inspect := fun k => (k,next k))
      (getCalls := fun row => .ok (row.2.getD [])) (add := UsesGraph.add) (start := {}) ran
    unfold affected
    rw [ex]
    exact ⟨_,rfl⟩

end ViveProofs.Packages.BankWrites
