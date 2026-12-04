-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Verify
import Vive.C.Service.Runtime.Bridge.Store
import Vive.C.Service.Body.Requests

/-!
# Projecting physical service state into the C worker interpreter

The public model omits a log's spare capacity and the physical
bits of vacant words. These bits can have arbitrary values. In an
ordinary build the interpreters keep an unobserved ghost receipt
history for use by the same worker operations.
-/
namespace Vive.C.Service.Runtime

namespace Bridge
open Body (Active World Status)

structure Hidden where
  capacity : Nat := 0
  pending : UInt64 := 0
  last : UInt64 := 0

def raw (a : Active) (args : Args) (h : Hidden) : Frame :=
  let w := a.world
  let fifo := w.libraries.fifo
  let queue := Queue.mk w.tx fifo.rx w.pending.isSome (w.pending.getD h.pending) ⟨fifo.sent,h.capacity⟩ fifo.received
  let local_ := Local.mk a.seen.peerClosed a.seen.last.isSome (a.seen.last.getD h.last)
  let publication := Publication.mk w.tickets w.first w.libraries.publication
  {args,queue,local_,publication}

def optional (set : Bool) (value : UInt64) := if set then some value else none

@[simp] theorem hidden (v : Option UInt64) (stale) : optional v.isSome (v.getD stale) = v := by cases v <;> rfl

@[simp] theorem lit_on : optional true x = some x := rfl
@[simp] theorem lit_off : optional false x = none := rfl

def localView (v : Local) : Body.Local := ⟨v.closed,optional v.hasLast v.last⟩

def installQueue (q : Queue) (w : World) : World :=
  let fifo := FIFO.mk q.journal.sent q.received q.rx
  {w with tx := q.tx,pending := optional q.full q.pending,libraries := {w.libraries with fifo}}

def installPublication (p : Publication) (w : World) :=
  {w with tickets := p.count,first := p.first,libraries := {w.libraries with publication := p.observed}}

def apply (a : Active) (mon : Monitor) (f : Frame) : Active :=
  match mon with
  | .channel => {a with seen := localView f.local_,world := installQueue f.queue a.world}
  | .publication => {a with world := installPublication f.publication a.world}

theorem capture (a : Active) (args : Args) (h : Hidden) (mon : Monitor) : apply a mon (raw a args h) = a := by
  cases mon <;> simp [apply,installQueue,installPublication,localView,raw]

def store (a : Active) (dst : Option Nat) : Option UInt64 → Option Active
  | none => some a
  | some word => do return {a with world := ← Body.set a.world a.frame (← dst) (.word word)}

def resume (a : Active) (mon : Monitor) (dst : Option Nat) (yes no : String) : Outcome → Option Status
  | .waiting => some (.waiting a)
  | .returned (some b) f => do
    let next := apply (← store a dst f.output) mon f
    return next.jump next.world (if b then yes else no)
  | _ => none

def action (files : Files) (method : Method) (a : Active) (args : Args) (h : Hidden)
    (dst : Option Nat) (yes no : String) : Option Status := do
  let out ← (← invoke files true method (raw a args h)).toOption
  resume a method.monitor dst yes no out

def prefix_ (files : Files) (method : Method) (a : Active) (args : Args) (h : Hidden) : Option Active := do
  let .returned none f ← (← invoke files true method (raw a args h)).toOption | none
  return apply a method.monitor f

end Bridge

end Vive.C.Service.Runtime
