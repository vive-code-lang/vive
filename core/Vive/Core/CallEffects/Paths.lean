-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Policy

/-! In a graph with resolved method dispatch, each denied name has a
    finite call chain ending at a local violation of the policy. -/
namespace Vive.Core

/-- Each step chooses a particular checked declaration and a feasible
    call site or callback. A recursive cycle needs a local violation
    before it can exclude any procedure. -/
inductive CallPolicy.Excludes (policy : CallPolicy) (procs : List CheckedProc)
    (native : Std.HashSet String) : String → Prop where
  | violation (member : q ∈ procs) (reason : ¬ CallPolicy.Satisfies q policy native) :
      Excludes policy procs native q.decl.name
  | caller (member : q ∈ procs) (site : q.Invokes callee types)
      (excluded : Excludes policy procs native callee) : Excludes policy procs native q.decl.name

private theorem collected {policy : CallPolicy} {procs : List CheckedProc}
    (run : policy.collectBodies native qs direct edges = .ok (seeds,graph)) (members : qs ⊆ procs)
    (seeding : ∀ n ∈ direct, policy.Excludes procs native n)
    (calling : ∀ a b, (a,b) ∈ edges → policy.Excludes procs native b → policy.Excludes procs native a) :
    (∀ n ∈ seeds, policy.Excludes procs native n) ∧
      (∀ a b, (a,b) ∈ graph → policy.Excludes procs native b → policy.Excludes procs native a) := by
  induction qs generalizing direct edges with
  | nil =>
    cases Except.ok.inj run
    exact ⟨seeding,calling⟩
  | cons q rest ih =>
    rw [CallPolicy.collectBodies] at run
    obtain ⟨reason,violation,run⟩ := Result.bind_ok run
    obtain ⟨calls,sites,run⟩ := Result.bind_ok run
    have member := members (List.mem_cons_self (a := q) (l := rest))
    refine ih run (fun _ m => members (List.mem_cons_of_mem q m)) ?_ ?_
    · cases reason with
      | none => exact seeding
      | some why =>
        intro n m
        rcases List.mem_cons.mp m with rfl | previous
        · exact .violation member (by simp [CallPolicy.satisfies_iff violation])
        · exact seeding n previous
    · intro a b m excluded
      rcases List.mem_append.mp m with added | previous
      · obtain ⟨site,atSite,e⟩ := List.mem_map.mp added
        cases e
        exact .caller member ((CheckedProc.callSites_iff sites).mp atSite) excluded
      · exact calling a b previous excluded

theorem CallRestrictions.Closed.blocked {r : CallRestrictions} (h : r.Closed policy procs)
    (excluded : CallPolicy.Excludes policy procs r.nativeTypes name) : name ∈ r.blocked := by
  induction excluded with
  | violation member reason =>
    apply Classical.byContradiction
    intro allowed
    exact reason ((CallPolicy.satisfies_iff (h _ member allowed).1).mpr rfl)
  | caller member site _ ih =>
    apply Classical.byContradiction
    intro allowed
    obtain ⟨_,read,all⟩ := (h _ member allowed).2
    exact all _ ((CheckedProc.callSites_iff read).mpr site) ih

/-- Exact reachability of a violating declaration by its call sites.
    This includes the root itself. -/
theorem Checked.restrictions_exact {p : Checked} (concrete : p.methods = [])
    (issued : p.callRestrictions [] policy = .ok r) :
    name ∈ r.blocked ↔ CallPolicy.Excludes policy p.procs r.nativeTypes name := by
  obtain ⟨blocked,closed⟩ := Checked.restrictions_closed issued
  refine ⟨?_, closed.blocked⟩
  rw [blocked,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]
  obtain ⟨_,seeds,edges,run,solved⟩ := Checked.restrictions_bodies concrete issued
  obtain ⟨roots,steps⟩ := collected (procs := p.procs) run (by simp) (by simp) (by simp)
  exact dependents_generated solved _ roots steps name

end Vive.Core
