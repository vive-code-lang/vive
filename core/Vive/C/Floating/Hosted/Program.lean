-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Program
import Vive.C.Floating.Ambient.Definitions

/-!
# A mixed C call stack with synchronous numeric handlers

Ordinary definitions use the existing worker and stack semantics.
At a call without a matching ordinary worker, resolve the numeric
handler by its actual C symbol. The invocation transfers the
ordered arguments into its formal parameter cells. An ordinary
handler response writes through the caller's passed pointers and
continues at the label for the returned status. The ambient state
follows the entire trace.
-/

namespace Vive.C.Floating.Hosted

open Program (State Saved)
open Scalar (Invocation Store)

structure Pending where
  caller : Worker
  parents : List Saved
  memory : Store
  call : Scalar.Invocation
  handler : Ambient.Handler

def pending (texts : List String) : State → Option Pending
  | .running w cur parents => do
    let some (.call site) := w.fetch cur.label | none
    guard ((Program.resolve texts site.symbol).isNone)
    let h ← Ambient.resolve texts site.symbol
    return ⟨w,parents,cur.store,site,h⟩
  | _ => none

abbrev Pending.input (q : Pending) := q.call.transferred q.handler.params q.caller.address q.memory

def Pending.restore (q : Pending) (ok : Bool) (ret : Store) : State :=
  .running q.caller ⟨q.call.exit ok,q.call.restore q.caller.address q.memory ret⟩ q.parents

def Pending.step (q : Pending) (host : IEEE.Ambient.Formula.Host σ) (st : σ) (next : State) (after : σ) :=
  q.call.accepts q.handler.params q.caller.address q.memory ∧
    ∃ ok ret, q.handler.Run host q.input st ok ret after ∧ next = q.restore ok ret

def Step (texts : List String) (platform : Platform) (host : IEEE.Ambient.Formula.Host σ)
    (current : State) (st : σ) (next : State) (after : σ) :=
  match current with
  | .running .. =>
    match pending texts current with
    | some q => q.step host st next after
    | none => next = Program.step (Program.resolve texts) platform current ∧ after = st
  | _ => False

inductive Trace (texts : List String) (platform : Platform) (host : IEEE.Ambient.Formula.Host σ) :
    Nat → State → σ → State → σ → Prop where
  | refl : Trace texts platform host 0 x st x st
  | step (first : Step texts platform host x st y next) (tail : Trace texts platform host n y next z final) :
      Trace texts platform host (n+1) x st z final

end Vive.C.Floating.Hosted
