-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Permissions
import Vive.Core.CallEffects.Policy
import Vive.Core.CallEffects.Closure

/-! Each field of the combined permission query is the single-policy
    result, including the concrete and open method decisions. -/
namespace Vive.Core

namespace CallPolicy

theorem Satisfies.concurrent (h : Satisfies q .isolated external) : Satisfies q .concurrent external := by
  obtain ⟨⟨⟨fault,leaf⟩,_,storage⟩,sites⟩ := h
  refine ⟨⟨⟨fault,?_⟩,by simp +decide,fun _ => storage rfl⟩,?_⟩
  · cases eq : q.decl.nativeLeaf with
    | none => trivial
    | some kind => cases kind <;> simp_all +decide [granted]
  intro pc ins local_ seen at_
  obtain ⟨ok,args⟩ := sites pc ins local_ seen at_
  constructor
  · unfold allowed at ok ⊢
    split <;> simp_all +decide
  unfold arguments at args ⊢
  split <;> simp_all +decide

theorem Satisfies.noFault (h : Satisfies q .concurrent external) : Satisfies q .noFault other := by
  obtain ⟨⟨⟨fault,leaf⟩,_,_⟩,sites⟩ := h
  refine ⟨⟨⟨fault,?_⟩,by simp +decide,by simp +decide⟩,?_⟩
  · cases eq : q.decl.nativeLeaf with
    | none => trivial
    | some kind => cases kind <;> simp_all +decide [granted]
  intro pc ins local_ seen at_
  obtain ⟨ok,_⟩ := sites pc ins local_ seen at_
  constructor
  · unfold allowed at ok ⊢
    split <;> simp_all +decide
  unfold arguments
  split <;> simp +decide

end CallPolicy

private def CallPolicies.get (r : CallPolicies α) : CallPolicy → α
  | .noFault => r.faults
  | .concurrent => r.workers
  | .isolated => r.isolation

private def providers (native : Std.HashSet String) (policy : CallPolicy) :=
  if policy == .noFault then {} else native

private theorem local_projection {q : CheckedProc} (valid : q.callSites.isOk)
    (native : Std.HashSet String) (seeds : CallPolicies (List String)) (policy : CallPolicy) :
    ∃ next issue, CallPolicies.add native q seeds = .ok next ∧
      q.violation? policy (providers native policy) = .ok issue ∧
      next.get policy = if issue.isSome then q.decl.name :: seeds.get policy else seeds.get policy := by
  obtain ⟨i,hi⟩ := q.violation_ok (policy := .isolated) (native := native) valid
  obtain ⟨w,hw⟩ := q.violation_ok (policy := .concurrent) (native := native) valid
  obtain ⟨f,hf⟩ := q.violation_ok (policy := .noFault) (native := {}) valid
  have iw (clean : i = none) : w = none :=
    (CallPolicy.satisfies_iff hw).mp ((CallPolicy.satisfies_iff hi).mpr clean).concurrent
  have wf (clean : w = none) : f = none :=
    (CallPolicy.satisfies_iff hf).mp ((CallPolicy.satisfies_iff hw).mpr clean).noFault
  let update := fun (issue : Option PolicyViolation) direct =>
    if issue.isSome then q.decl.name :: direct else direct
  refine ⟨⟨update f seeds.faults, update w seeds.workers, update i seeds.isolation⟩,
    CallPolicies.get ⟨f,w,i⟩ policy,?_,?_,?_⟩
  · unfold CallPolicies.add
    cases i <;> cases w <;> cases f <;> simp_all [update,bind,Except.bind,pure,Except.pure]
  · cases policy <;> assumption
  · cases policy <;> rfl

private theorem collect_projection (qs : List CheckedProc) (prior : CallPolicies (List String))
    (edges : List (String × String)) (native : Std.HashSet String) (policy : CallPolicy) :
    policy.collectBodies (providers native policy) qs (prior.get policy) edges =
      (CallPolicy.collect (CallPolicies.add native) qs prior edges).map (fun (seeds,g) => (seeds.get policy,g)) := by
  induction qs generalizing prior edges with
  | nil => rfl
  | cons q qs ih =>
    rw [CallPolicy.collectBodies_cons,CallPolicy.collect]
    cases flow : q.bodyFlow with
    | error e =>
      simp only [CallPolicies.add,CheckedProc.violation?,CheckedProc.filterMapReachable,CheckedProc.callSites,
        flow,bind,Except.bind,pure,Except.pure,Except.map]
      cases policy.declarationIssue? (providers native policy) q.decl <;>
        cases CallPolicy.isolated.declarationIssue? native q.decl <;>
        cases CallPolicy.concurrent.declarationIssue? native q.decl <;>
        cases CallPolicy.noFault.declarationIssue? {} q.decl <;> rfl
    | ok f =>
      have sites : q.callSites = .ok f.calls := by simp [CheckedProc.callSites,flow,Except.map]
      obtain ⟨next,issue,added,checked,update⟩ := local_projection (by rw [sites]; rfl) native prior policy
      rw [checked,added,sites]
      simp only [bind,Except.bind]
      rw [←update]
      exact ih next _

private theorem propagate_native {native other : Std.HashSet String}
    (run : CallPolicy.propagate p insts ⟨native,missing,direct,edges⟩ = .ok r) :
    CallPolicy.propagate p insts ⟨other,missing,direct,edges⟩ = .ok {r with nativeTypes := other} := by
  unfold CallPolicy.propagate CallPolicy.Sources.names at run ⊢
  obtain ⟨names,walk,run⟩ := Result.bind_ok run
  obtain ⟨decisions,selected,run⟩ := Result.bind_ok run
  obtain ⟨effects,profile,run⟩ := Result.bind_ok run
  cases Except.ok.inj run
  simp only [walk,selected,profile,bind,Except.bind,pure,Except.pure]

theorem Checked.withCallPolicies_eq (p : Checked) (insts : List ProcInstance)
    (finish : CallRestrictions → CallRestrictions → Thunk (Result CallRestrictions) → Result α) :
    p.withCallPolicies insts finish = (do
      let faults ← p.callRestrictions insts .noFault
      let workers ← p.callRestrictions insts .concurrent
      finish faults workers (Thunk.mk fun _ => p.callRestrictions insts .isolated)) := by
  obtain ⟨native,stored⟩ := CallPolicy.Storage.total p.records
  let methods := CallPolicy.Methods.collect p.methods
  let scanned := CallPolicy.collect (CallPolicies.add native) p.procs ⟨[],[],[]⟩ methods.2
  have derive (policy : CallPolicy) : p.callRestrictions insts policy = (do
      let (seeds,g) ← scanned
      CallPolicy.propagate p insts ⟨(providers native policy),methods.1,(seeds.get policy),g⟩) := by
    have got : policy.native p = .ok (providers native policy) := by
      unfold CallPolicy.native providers
      split <;> first | rfl | exact stored
    have collected := collect_projection p.procs ⟨[],[],[]⟩ methods.2 native policy
    have empty : CallPolicies.get ⟨[],[],[]⟩ policy = ([] : List String) := by cases policy <;> rfl
    rw [empty] at collected
    unfold Checked.callRestrictions CallPolicy.sources
    simp only [bind_assoc,pure_bind,got,bind,Except.bind]
    rw [collected]
    unfold scanned
    cases CallPolicy.collect (CallPolicies.add native) p.procs ⟨[],[],[]⟩ methods.2 <;> rfl
  unfold Checked.withCallPolicies
  rw [derive,derive,derive,stored]
  unfold scanned methods
  simp only [providers,CallPolicies.get,bind,Except.bind,pure,Except.pure]
  cases CallPolicy.collect (CallPolicies.add native) p.procs ⟨[],[],[]⟩ (CallPolicy.Methods.collect p.methods).2 with
  | error _ => rfl
  | ok row =>
    obtain ⟨seeds,edges⟩ := row
    simp +decide only [reduceIte]
    cases faults : CallPolicy.propagate p insts ⟨{},(CallPolicy.Methods.collect p.methods).1,seeds.faults,edges⟩ with
    | error _ => rfl
    | ok r =>
      have worker :
          (if seeds.workers == seeds.faults then .ok {r with nativeTypes := native}
           else CallPolicy.propagate p insts ⟨native,methods.1,seeds.workers,edges⟩) =
          CallPolicy.propagate p insts ⟨native,methods.1,seeds.workers,edges⟩ := by
        split
        · rename_i same
          rw [eq_of_beq same]
          exact (propagate_native faults).symm
        · rfl
      dsimp only
      rw [worker]
      cases workers : CallPolicy.propagate p insts ⟨native,methods.1,seeds.workers,edges⟩ with
      | error _ => rfl
      | ok w =>
        dsimp only
        by_cases same : seeds.isolation = seeds.workers
        · rw [same,workers]
          simp
        · simp [same]

theorem Checked.callPolicies_eq (p : Checked) (insts : List ProcInstance) :
    p.callPolicies insts = (do
      let faults ← p.callRestrictions insts .noFault
      let workers ← p.callRestrictions insts .concurrent
      let isolation ← p.callRestrictions insts .isolated
      return ⟨faults,workers,isolation⟩) := by
  rw [Checked.callPolicies, Checked.withCallPolicies_eq]
  rfl

theorem Checked.callPolicies_ok {p : Checked} (run : p.callPolicies insts = .ok all) :
    p.callRestrictions insts .noFault = .ok all.faults ∧
    p.callRestrictions insts .concurrent = .ok all.workers ∧
    p.callRestrictions insts .isolated = .ok all.isolation := by
  rw [Checked.callPolicies_eq] at run
  obtain ⟨_,faults,run⟩ := Result.bind_ok run
  obtain ⟨_,workers,run⟩ := Result.bind_ok run
  obtain ⟨_,isolated,run⟩ := Result.bind_ok run
  cases Except.ok.inj run
  exact ⟨faults,workers,isolated⟩

end Vive.Core
