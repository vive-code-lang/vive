-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Witness.Decision

/-! Call effects at roots whose static call graph never reaches a
    registered method. Other modules can retain their own method tables. -/
namespace ViveProofs.Packages.Instances.Witness
open Vive.Core

variable {p : Checked} {policy : CallPolicy} {r : CallRestrictions} {i : ProcInstance}

inductive ReachesMethod (p : Checked) : String → Prop where
  | method (entry : (n,b) ∈ p.methods) : ReachesMethod p n
  | caller (worker : q ∈ p.procs) (site : q.Invokes n ts) (child : ReachesMethod p n) :
      ReachesMethod p q.decl.name

def Direct (p : Checked) (name : String) := ¬ReachesMethod p name

theorem Direct.empty (plain : p.methods = []) : Direct p n := by
  intro use
  induction use with
  | method entry => simp [plain] at entry
  | caller _ _ _ ih => exact ih

theorem Direct.called (plain : Direct p q.decl.name) (member : q ∈ p.procs) (site : q.Invokes n ts) : Direct p n :=
  fun h => plain (.caller member site h)

theorem Direct.lookup (plain : Direct p n) : p.methods.lookup n = none := by
  cases hit : p.methods.lookup n
  · rfl
  exact (plain (.method (Resolution.lookup_mem hit))).elim

theorem Direct.same (plain : Direct p i.name) : destination p i = i := by
  simp [destination,plain.lookup,MethodTable.select,pure,Except.pure,Except.toOption]

private theorem choices (hit : n ∈ CallPolicy.Methods.choices p.methods) : ReachesMethod p n := by
  obtain ⟨⟨s,b⟩,mem,h⟩ := List.mem_filterMap.mp hit
  dsimp only at h
  split at h
  · cases h; exact .method mem
  contradiction

private def Propagates (p : Checked) (edges : List (String × String)) :=
  ∀ n k, (n,k) ∈ edges → ReachesMethod p k → ReachesMethod p n

private theorem collected {native : Std.HashSet String} (ran : CallPolicy.collectBodies policy native qs roots edges = .ok (seeds,graph))
    (members : qs ⊆ p.procs) (start : Propagates p edges) : Propagates p graph := by
  induction qs generalizing edges roots with
  | nil => cases ran; exact start
  | cons q rest ih =>
    rw [CallPolicy.collectBodies_cons] at ran
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨_,read,ran⟩ := Result.bind_ok ran
    apply ih ran (fun _ h => members (List.mem_cons_of_mem _ h))
    intro n k edge child
    rcases List.mem_append.mp edge with new | old
    · obtain ⟨pair,mem,eq⟩ := List.mem_map.mp new
      cases eq
      exact .caller (members List.mem_cons_self) ((CheckedProc.callSites_iff read).mp mem) child
    exact start _ _ old child

private theorem dependent (issued : p.callRestrictions pool policy = .ok r)
    (profile : r.openEffects = some f) (hit : f.dependent.contains n) : ReachesMethod p n := by
  obtain ⟨_,_,_,_,collect,_,_,_,read⟩ := Checked.restrictions_graph issued
  have closure := collected collect (fun _ m => m) (fun a b h _ =>
    choices ((CallPolicy.Methods.dispatch_iff p.methods).mp h).choice)
  rw [profile] at read
  unfold CallPolicy.openEffects at read
  dsimp only at read
  split at read
  · cases read
  split at read
  · cases read
  simp only [pure_bind] at read
  obtain ⟨_,_,read⟩ := Result.bind_ok read
  obtain ⟨needed,solved,read⟩ := Result.bind_ok read
  cases read
  have member : n ∈ needed := by simpa using hit
  exact dependents_generated solved (ReachesMethod p) (fun _ m => choices (List.mem_filter.mp m).1) closure n member

private theorem absent (plain : Direct p n) (issued : p.callRestrictions pool policy = .ok r)
    (profile : r.openEffects = some f) : f.methods[n]? = none := by
  have routes := Checked.restrictions_routes issued
  unfold CallRestrictions.Routes at routes
  rw [profile] at routes
  rw [routes.table]
  apply Std.HashMap.getElem?_ofList_of_contains_eq_false
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨⟨_,b⟩,m,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
  exact plain (.method (List.mem_filter.mp m).1)

theorem Direct.effect (plain : Direct p i.name) (issued : p.callRestrictions [] policy = .ok r)
    (excluded : policy.Excludes p i.name) : r.callEffect i.name i.types = .excluded := by
  have hit := (contains_iff issued i).mpr (by simpa using excluded)
  cases profile : r.openEffects with
  | none => simp [CallRestrictions.callEffect,Id.run,profile,hit]
  | some f =>
    have stable : f.dependent.contains i.name = false :=
      Bool.eq_false_iff.mpr (fun m => plain (dependent issued profile m))
    have blocked := Std.HashSet.mem_iff_contains.mp ((Checked.restrictions_exact issued).mpr excluded)
    simp [CallRestrictions.callEffect,Id.run,profile,absent plain issued profile,CallRestrictions.bodyEffect,
      table_entry issued i,stable,blocked]

end ViveProofs.Packages.Instances.Witness
