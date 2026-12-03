-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Arguments

/-! Execution of a synchronous C provider adapter. Each host invocation chooses its input and the previous contents of its output cell. Later invocations can depend on both the callback’s status and its visible output. Only issued worker calls enter the journal. An uninitialized staged word cannot be loaded. -/
namespace Vive.C.Callback

abbrev Slot := Option UInt64

inductive Status where
  | failure
  | success
  | fault
  deriving DecidableEq, Repr

def Status.ofBool (ok : Bool) := if ok then Status.success else .failure
def Status.code : Status → Int
  | .failure => 0
  | .success => 1
  | .fault => -1

structure Report where
  status : Status
  slot : Slot
  deriving DecidableEq, Repr

def Publish.copy (p : Publish) (tag : Bool) (old stage : Slot) : Option Slot :=
  if p.when tag then stage.map some else some old

/-- Return from the provider's C wrapper. A stored fault is tested
    before the code that loads the host's staged output. -/
def Adapter.finish (a : Adapter) (flag ok : Bool) (stage result : Slot) : Option Report := do
  if a.raiseFault && flag then return ⟨.fault,result⟩
  return ⟨.ofBool ok,← a.publish.copy ok result stage⟩

inductive Script (δ : Type)
  | done (ok : Bool) (stage : Slot)
  | call (args : List δ) (previous : Slot) (next : Bool → Slot → Script δ)

def Script.encode : Script (Data α) → Script (Raw α)
  | .done ok stage => .done ok stage
  | .call args previous k => .call (flat args) previous (fun tag cell => (k tag cell).encode)

abbrev Machine (α σ : Type) := String → List (Data α) → σ → Option (Report × σ)

structure Event (α σ : Type) where
  inputs : List (Data α)
  before : σ
  response : Report
  next : σ
  deriving DecidableEq, Repr

structure Journal (α σ : Type) where
  events : List (Event α σ)
  state : σ
  output : Report
  deriving DecidableEq, Repr

def Journal.add (e : Event α σ) (j : Journal α σ) := {j with events := e :: j.events}

structure Returned where
  flag : Bool
  tag : Bool
  slot : Slot
  deriving DecidableEq, Repr

def Trampoline.return_ (t : Trampoline) (flag : Bool) (result : Report) (old : Slot) : Option Returned := do
  if t.catchFault && result.status.code < 0 then return ⟨true,false,old⟩
  let tag := result.status.code != 0
  return ⟨flag,tag,← t.publish.copy tag old result.slot⟩

/-- Evaluate the callback’s guard before packing arguments or
    invoking a worker. The state represents the edited receiver and
    any memory it can reach. It survives every ordinary return. -/
def Trampoline.enter (t : Trampoline) (worker : Machine α σ) (args : List (Raw α))
    (previous : Slot) (ctx : σ) (flag : Bool) (k : Returned → σ → Option (Journal α σ)) : Option (Journal α σ) := do
  if t.guardFault && flag then k ⟨flag,false,previous⟩ ctx
  else
    let inputs ← t.pack args
    let (report,changed) ← worker t.target inputs ctx
    let out ← t.return_ flag report previous
    let tail ← k out changed
    return tail.add ⟨inputs,ctx,report,changed⟩

def Adapter.run (a : Adapter) (worker : Machine α σ) (result : Slot) :
    Script (Raw α) → σ → Bool → Option (Journal α σ)
  | .done ok stage,ctx,flag => do return ⟨[],ctx,←a.finish flag ok stage result⟩
  | .call args previous k,ctx,flag =>
    a.callback.enter worker args previous ctx flag fun out next =>
      a.run worker result (k out.tag out.slot) next out.flag

abbrev Host (α : Type) := String → List (Raw α) → Option (Script (Raw α))

def Adapter.invoke (a : Adapter) (host : Host α) (worker : Machine α σ) (ctx : σ)
    (values : List (Data α)) (old : Slot) : Option (Journal α σ) := do
  let inputs ← a.send values
  let calls ← host a.symbol inputs
  a.run worker old calls ctx false

/-- A fault precludes every subsequent worker invocation, including
    invocations selected in response to a failed retry. The host may
    finish with either status and any contents of its result cell. -/
theorem Adapter.silenced (a : Adapter) (pre : a.callback.guardFault) (post : a.raiseFault)
    (script : Script (Raw α)) : a.run machine_ result script ctx true = some ⟨[],ctx,⟨.fault,result⟩⟩ := by
  induction script with
  | done ok stage => simp [Adapter.run,Adapter.finish,post]
  | call args old k ih => simp [Adapter.run,Trampoline.enter,pre,ih]

end Vive.C.Callback
