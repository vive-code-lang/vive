-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Closure
import Vive.Core.CallEffects.Policy
import Vive.Core.CallEffects.Storage.Resolve

/-! The conservative name-level exclusion set follows static calls and
    method bindings to a policy violation or an unbound signature. -/
namespace Vive.Core

/-- The policy consults representation dependencies for concurrent and
    isolated calls. Its separate fault check ignores representation. -/
theorem CallPolicy.local_iff (native : CallPolicy.native policy p = .ok index)
    (read : CheckedProc.violation? q policy index = .ok issue) :
    Satisfies q policy (Storage.External p.records) ↔ issue = none := by
  rw [← satisfies_iff read]
  by_cases requested : (policy != .noFault) = true
  · have exact_ : Storage.External p.records = (fun t => nativeInput index t = true) :=
      funext fun _ => propext (Storage.native_iff requested native).symm
    rw [exact_]
  have args (ins) : arguments policy (Storage.External p.records) ins ↔
      arguments policy (fun t => nativeInput index t) ins := by
    unfold arguments
    split <;> simp [requested]
  simp [Satisfies,Header,requested,args]

/-- Each step chooses a particular checked declaration and a feasible
    call site, callback or registered implementation. A path ends
    on a local violation or a method missing all implementations. -/
inductive CallPolicy.Excludes (policy : CallPolicy) (p : Checked) : String → Prop where
  | violation (member : q ∈ p.procs) (reason : ¬ CallPolicy.Satisfies q policy (CallPolicy.Storage.External p.records)) :
      Excludes policy p q.decl.name
  | caller (member : q ∈ p.procs) (site : q.Invokes callee types)
      (excluded : Excludes policy p callee) : Excludes policy p q.decl.name
  | unbound (source : Methods.Missing p.methods n) : Excludes policy p n
  | dispatch (registered : Methods.Dispatch p.methods n target)
      (excluded : Excludes policy p target) : Excludes policy p n

private theorem collected {policy : CallPolicy} {p : Checked} (storage : policy.native p = .ok native)
    (run : policy.collectBodies native qs direct edges = .ok (seeds,graph)) (members : qs ⊆ p.procs)
    (seeding : ∀ n ∈ direct, policy.Excludes p n)
    (calling : ∀ a b, (a,b) ∈ edges → policy.Excludes p b → policy.Excludes p a) :
    (∀ n ∈ seeds, policy.Excludes p n) ∧
      (∀ a b, (a,b) ∈ graph → policy.Excludes p b → policy.Excludes p a) := by
  induction qs generalizing direct edges with
  | nil =>
    cases Except.ok.inj run
    exact ⟨seeding,calling⟩
  | cons q rest ih =>
    rw [CallPolicy.collectBodies_cons] at run
    obtain ⟨reason,violation,run⟩ := Result.bind_ok run
    obtain ⟨calls,sites,run⟩ := Result.bind_ok run
    have member := members (List.mem_cons_self (a := q) (l := rest))
    refine ih run (fun _ m => members (List.mem_cons_of_mem q m)) ?_ ?_
    · cases reason with
      | none => exact seeding
      | some why =>
        intro n m
        rcases List.mem_cons.mp m with rfl | previous
        · exact .violation member (by simp [CallPolicy.local_iff storage violation])
        · exact seeding n previous
    · intro a b m excluded
      rcases List.mem_append.mp m with added | previous
      · obtain ⟨site,atSite,e⟩ := List.mem_map.mp added
        cases e
        exact .caller member ((CheckedProc.callSites_iff sites).mp atSite) excluded
      · exact calling a b previous excluded

theorem CallRestrictions.Closed.blocked {r : CallRestrictions} (h : r.Closed policy p.procs)
    (methods : r.Bound p.methods) (storage : CallPolicy.native policy p = .ok r.nativeTypes)
    (excluded : CallPolicy.Excludes policy p name) : name ∈ r.blocked := by
  induction excluded with
  | violation member reason =>
    apply Classical.byContradiction
    intro allowed
    exact reason ((CallPolicy.local_iff storage (h _ member allowed).1).mpr rfl)
  | caller member site _ ih =>
    apply Classical.byContradiction
    intro allowed
    obtain ⟨_,read,all⟩ := (h _ member allowed).2
    exact all _ ((CheckedProc.callSites_iff read).mpr site) ih

  | unbound source =>
    exact Classical.byContradiction (fun h => (methods _ h).1 source)
  | dispatch registered _ ih =>
    exact Classical.byContradiction (fun h => (methods _ h).2 _ registered ih)

/-- The name-level result includes every registered method edge. It is
    independent of any per-instance decisions for the supplied tuples. -/
theorem Checked.restrictions_exact {p : Checked} (issued : p.callRestrictions insts policy = .ok r) :
    name ∈ r.blocked ↔ CallPolicy.Excludes policy p name := by
  obtain ⟨blocked,storage,_,_,run,solved,_⟩ := Checked.restrictions_graph issued
  obtain ⟨closed,methods⟩ := Checked.restrictions_linked issued
  refine ⟨?_,closed.blocked methods storage⟩
  rw [blocked,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]
  obtain ⟨roots,steps⟩ := collected storage run (by simp) (by simp)
    (fun a b edge => CallPolicy.Excludes.dispatch ((CallPolicy.Methods.dispatch_iff _).mp edge))
  apply dependents_generated solved _ ?_ steps
  intro n hit
  rcases List.mem_append.mp hit with left | right
  · exact .unbound ((CallPolicy.Methods.missing_iff _).mp left)
  · exact roots n right

end Vive.Core
