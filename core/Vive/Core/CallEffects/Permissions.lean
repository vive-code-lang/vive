-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects

/-! Inspection and package admission need all three policies. An isolated
    body is also safe to call concurrently, and a concurrent body cannot
    fault. For such bodies one local scan suffices. -/
namespace Vive.Core

structure CallPolicies (α : Type := CallRestrictions) where
  faults : α
  workers : α
  isolation : α

def CallPolicies.add (native : CallPolicy.Storage.Index) (q : CheckedProc)
    (direct : CallPolicies (List String)) : Result (CallPolicies (List String)) := do
  if (← q.violation? .isolated native).isNone then return direct
  let direct := {direct with isolation := q.decl.name :: direct.isolation}
  if (← q.violation? .concurrent native).isNone then return direct
  let direct := {direct with workers := q.decl.name :: direct.workers}
  if (← q.violation? .noFault {}).isNone then return direct
  return {direct with faults := q.decl.name :: direct.faults}

/-- Share the local scan. Equal exclusions need one transitive closure.
    Inference may never request the isolation result. -/
@[specialize finish] def Checked.withCallPolicies (p : Checked) (instances : List ProcInstance)
    (finish : CallRestrictions → CallRestrictions → Thunk (Result CallRestrictions) → Result α) : Result α := do
  let native := CallPolicy.Storage.index p.records p.procs p.methods
  let (missing,edges) := CallPolicy.Methods.collect p.methods
  let (direct,edges) ← CallPolicy.collect (CallPolicies.add native) p.procs ⟨[],[],[]⟩ edges
  let faults ← CallPolicy.propagate p instances ⟨{},missing,direct.faults,edges⟩
  let workers ← (if direct.workers == direct.faults then pure {faults with nativeTypes := native}
    else CallPolicy.propagate p instances ⟨native,missing,direct.workers,edges⟩)
  let isolation := Thunk.mk fun _ =>
    if direct.isolation == direct.workers then pure workers
    else CallPolicy.propagate p instances ⟨native,missing,direct.isolation,edges⟩
  finish faults workers isolation

def Checked.callPolicies (p : Checked) (instances : List ProcInstance) : Result CallPolicies :=
  p.withCallPolicies instances fun faults workers isolation => do
    return ⟨faults, workers, ← isolation.get⟩

end Vive.Core
