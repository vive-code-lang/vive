-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Policy
import ViveProofs.Scheduling.Workers.Index
import ViveProofs.Scheduling.Workers.Location
import ViveProofs.Scheduling.Workers.Agreement
import ViveProofs.Scheduling.Scope.Windows.Frontend

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph
open Scope.Windows (Target)

/-- A worker reachable under this access mode has a checked source body
    and no path to a scope, a declared grant or an external spawn grant. -/
def Safe (m : CheckedModule) (k : Key) := Accepted (index m) (ValidWorker m.types) k ∧ ¬Effects.NeedsSpawn m k.1

private theorem localScope (found : checkedStatements fn = some xs) (has : Effects.Generation.InBlock xs) :
    Effects.Generation.LocalScope fn := by
  unfold checkedStatements functionDecl at found
  cases shape : fn.decl.value <;> rw [shape] at found
  case function d =>
    dsimp only at found
    cases body : d.body <;> rw [body] at found <;> cases found
    exact ⟨d,shape,by rw [body]; exact has⟩
  all_goals
    cases found
    change Effects.Generation.InBlock #[] at has
    simp [Effects.Generation.InBlock] at has

/-- The transitive authority result excludes nested task scopes even
    in branches never taken by the worker. -/
theorem Safe.no_scope (h : Safe m k) (row : (index m)[k.1]? = some f) (body : checkedStatements f = some xs) :
    ¬Effects.Generation.InBlock xs := by
  intro has
  obtain ⟨mem,name⟩ := indexed m row
  have local_ := localScope body has
  exact h.2 ⟨_,.here,.inr ⟨f,mem,name,.inl local_⟩⟩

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

/-- Every child and foreground target has a closed, effect-free
    traversal under the returned module’s own type and binding tables. -/
theorem frontend_workers (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) :
    ∃ plan edit, Scope.Parsed group raw plan ∧ ((partition? plan).isSome → edit = true) ∧ Launches front.checked f plan edit :=
  scope_workers (Effects.frontend_effects ok) (frontend_validated ok) member body site

/-- No worker target of an admitted scope reaches a source of spawn
    authority in the returned module's call graph. -/
theorem frontend_worker_pure (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) (plan : Scope.Parsed group raw s)
    (worker : w ∈ s.workers) (target : Target f w.call name) : ¬Effects.NeedsSpawn front.checked name := by
  obtain ⟨s',edit,p,_,workers⟩ := frontend_workers ok member body site
  have source := (Scope.scope_iff (path := f.path)).mpr plan
  have actual := (Scope.scope_iff (path := f.path)).mpr p
  cases Except.ok.inj (source.symm.trans actual)
  obtain ⟨n,found,safe⟩ := workers w worker
  cases CallTarget.procedure.inj (Option.some.inj (target.symm.trans found))
  exact safe.worker.2

/-- Resolve a scope identified in the original source before applying
    the transitive policy of the returned checked worker table. -/
theorem source_workers (ok : Frontend.admit graph provider opts = .ok front)
    (published : Effects.Link.Published graph provider opts u d f front.checked row fn)
    (body : f.body = .statements xs) (site : Scope.Within xs group raw) :
    ∃ mapped plan edit, Effects.Link.Renaming graph provider opts u f raw mapped ∧ Scope.Parsed group mapped plan ∧
      ((partition? plan).isSome → edit = true) ∧ Launches front.checked row plan edit := by
  obtain ⟨_,mapped,checked,hit,rel⟩ := source_group published body site
  obtain ⟨plan,edit,parsed,mode,workers⟩ := frontend_workers ok published.member checked hit
  exact ⟨mapped,plan,edit,rel,parsed,mode,workers⟩

end ViveProofs.Scheduling.Workers
