-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Policy
import ViveProofs.Scheduling.Workers.Index
import ViveProofs.Scheduling.Scope.Windows.Frontend

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph
open Scope.Windows (Target)

/-- A worker reachable under this access mode has a checked source body
    and no path to a scope, a declared grant or an external spawn grant. -/
def Safe (m : CheckedModule) (k : Key) := Accepted (index m) (ValidWorker m.types) k ∧ ¬Effects.NeedsSpawn m k.1

def SafeFrom (m : CheckedModule) (root : Key) := ∀ k, Chain (index m) root k → Safe m k

theorem SafeFrom.worker (tree : SafeFrom m k) : Safe m k := tree k .here

theorem SafeFrom.callee (tree : SafeFrom m k) (fn : (index m)[k.1]? = some f) (edge : name ∈ f.calls) :
    SafeFrom m (name,k.2) := by
  have child : Chain (index m) k (name,k.2) := .callee .here fn edge
  exact fun _ path => tree _ (child.trans path)

theorem SafeFrom.typed_call (tree : SafeFrom m k) (effects : Effects.CheckedEffects units pub m)
    (fn : (index m)[k.1]? = some f) (target : Target f expr name) : SafeFrom m (name,k.2) :=
  tree.callee fn (target.called (effects.covered f (indexed m fn).1))

theorem from_root (effects : Effects.CheckedEffects units pub m)
    (closed : Closed (index m) (ValidWorker m.types) roots) (seed : req ∈ roots) : SafeFrom m (key req) := by
  intro k path
  have ok := closed k ⟨req,seed,path⟩
  refine ⟨ok,?_⟩
  obtain ⟨f,found,_,_,pure,_⟩ := ok
  obtain ⟨mem,name⟩ := indexed m found
  rw [←name,←effects.authority f mem,pure]
  simp

def Launches (m : CheckedModule) (f : CheckedFunction) (plan : Concurrency.Scope) (edit : Bool) :=
  ∀ w ∈ plan.workers, ∃ name, Target f w.call name ∧ SafeFrom m (name,edit)

/-- At every lexical scope the children and optional foreground use the
    transitive worker policy. A mutable partition selects editable mode. -/
theorem scope_workers (effects : Effects.CheckedEffects units pub m) (ok : validate m = .ok ())
    (member : f ∈ m.functions) (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) :
    ∃ plan edit, Scope.Parsed group raw plan ∧ ((partition? plan).isSome → edit = true) ∧ Launches m f plan edit := by
  have marked := Scope.Windows.scope_marked effects member body site
  obtain ⟨st,mem,at_⟩ := site
  obtain ⟨i,index⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨roots,generated,closed⟩ := (validate_closed m).mp ok
  obtain ⟨plan,mode,outer,source,p,policy,worker⟩ :=
    Scope.Windows.queue_workers generated member marked body index at_ (effects.covered f member)
  refine ⟨plan,outer,p.parsed,fun h => policy (p.mode ▸ h),?_⟩
  intro w hit
  obtain ⟨name,target,seed⟩ := worker w hit
  have safe := from_root effects closed seed
  exact ⟨name,target,safe⟩

/-- Each selected worker and its callees have the source, formal and result
    checks made at the module's validation phase. The inferred invocation
    targets still agree at each site in the returned function. -/
theorem frontend_workers (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) :
    ∃ m plan edit, Effects.Same m front.checked ∧ Scope.Parsed group raw plan ∧
      ((partition? plan).isSome → edit = true) ∧ Launches m f plan edit := by
  obtain ⟨m,validated,effects,same⟩ := (Effects.ordinary_frontend ok (Effects.ordinary_of_member ok member)).validation
  obtain ⟨parent,pm,eq,_⟩ := same.member member
  have before : checkedStatements parent = some xs := by
    change checkedStatements (Effects.bodyView parent) = some xs
    rw [eq]
    exact body
  obtain ⟨plan,edit,parsed,partition,workers⟩ := scope_workers effects validated pm before site
  refine ⟨m,plan,edit,same,parsed,partition,?_⟩
  change Launches m (Effects.bodyView f) plan edit
  rw [←eq]
  exact workers

private theorem same_needs (same : Effects.Same m out) : Effects.NeedsSpawn m name ↔ Effects.NeedsSpawn out name :=
  same.bodies.required.trans (Effects.external_agreement m.types out.types out (fun _ _ => by rw [same.signatures]))

/-- No worker target of an admitted scope reaches a source of spawn
    authority in the returned module's call graph. -/
theorem frontend_worker_pure (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) (plan : Scope.Parsed group raw s)
    (worker : w ∈ s.workers) (target : Target f w.call name) : ¬Effects.NeedsSpawn front.checked name := by
  obtain ⟨m,s',edit,same,p,_,workers⟩ := frontend_workers ok member body site
  have source := (Scope.scope_iff (path := f.path)).mpr plan
  have actual := (Scope.scope_iff (path := f.path)).mpr p
  cases Except.ok.inj (source.symm.trans actual)
  obtain ⟨n,found,safe⟩ := workers w worker
  cases CallTarget.procedure.inj (Option.some.inj (target.symm.trans found))
  exact fun req => safe.worker.2 ((same_needs same).mpr req)

end ViveProofs.Scheduling.Workers
