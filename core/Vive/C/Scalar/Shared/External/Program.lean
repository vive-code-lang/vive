-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.External.Stages
import Vive.C.Scalar.Shared.Program
import Vive.C.Scalar.Foreign.Service

/-!
# External calls in the shared store

An unresolved internal symbol can resolve to a parsed C adapter.
The adapter binds its parameters in the same arena as an ordinary
worker. The host receives the input values and output positions,
and supplies a branch and staged values. Publication follows the
assignments of the chosen branch. Host state is threaded through
the common synchronous service driver.
-/
namespace Vive.C.Scalar.Shared.External
open Scalar.Foreign (Handler Query Reply Service BlockEffect Dispatch)

def resume (w : Worker B) (f : Frame) (site : Invocation) (stack : List (Saved B))
    (heap : Option Store) (ok : Bool) : State B :=
  match heap with
  | none => .undefined
  | some new => finish ok new (⟨w,f,site⟩ :: stack)

def request (h : Handler) (site : Invocation) (w : Worker B) (parent : Frame) (heap : Store)
    (stack : List (Saved B)) : Option (Query (State B)) := do
  let child ← parent.acquire site w.address h.params (fun _ => none) heap
  let region := parent.nest site w.address h.params.length
  let args ← h.capture (region.view child)
  return ⟨h.symbol,args,fun r => resume w parent site stack (publish region h r child) r.ok⟩

def invoke (texts : List String) (site : Invocation) (w : Worker B) (frame : Frame) (heap : Store)
    (stack : List (Saved B)) : BlockEffect (State B) :=
  match (Scalar.Foreign.resolve texts site.symbol).bind (request · site w frame heap stack) with
  | none => .pure .undefined
  | some q => .query q

def effect (texts : List String) (read : Worker.Resolver) (w : Worker) (frame : Frame) (cur : Exit)
    (stack : List Saved) (ops : Helpers := .specified) : BlockEffect State :=
  if let some (.call site) := w.fetch cur.label then
    if let some worker := read site.symbol then
      .pure (enterWith (some worker) site w frame cur.store stack)
    else invoke texts site w frame cur.store stack
  else .pure (step read w frame cur stack ops)

def dispatch (texts : List String) (read : Worker.Resolver) : Dispatch State
  | .running w f cur stack => some (effect texts read w f cur stack)
  | _ => none

def run (texts : List String) (service : Service σ) (fuel : Nat) (next : State × σ)
    (read := Worker.resolve texts) := Scalar.Foreign.drive (dispatch texts read) service fuel next

end Vive.C.Scalar.Shared.External
