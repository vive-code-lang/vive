-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language.Runtime
import Vive.Protocol.Rules
import Vive.Publish.Raw
import Vive.Interface.Settlement

/-! Raw channel, publication and transaction operations. Each consumes
one environment event and either waits or selects an exit. -/

namespace Vive.Channel

open Protocol (Value)
open Language (Effect)

structure Queue where
  ends : Rights := .both
  pending : List Value := []
  sent : List Value := []
  received : List Value := []
  discarded : List Value := []
  deriving Repr, DecidableEq

def Queue.push (g : Queue) (v : Value) : Queue :=
  {g with pending := g.pending ++ [v], sent := g.sent ++ [v]}

def Queue.pop (g : Queue) (v : Value) (tail : List Value) : Queue :=
  {g with pending := tail, received := g.received ++ [v]}

def Queue.close (g : Queue) : Side → Queue
  | .tx => {g with ends := g.ends.drop .tx}
  | .rx => {g with ends := g.ends.drop .rx, pending := [], discarded := g.pending ++ g.discarded}

inductive Status where | ok | wouldBlock | peerClosed | ioError
  deriving Repr, DecidableEq

structure Local where
  owned : Rights
  last : Option Value := none
  status : Status := .ok
  deriving Repr, DecidableEq

def noRoom (b : Bool) (x : Local) (q : Queue) : Effect Local Queue :=
  if b then .wait else .next false {x with status := .wouldBlock} q

/-- The raw send writes the supplied value. A wrong-kind packet can therefore
    reach a real consumer if the source checker is bypassed. An external false
    response models an I/O failure before an enqueue or dequeue commits. -/
def raw (capacity : Nat) (op : Op) (x : Local) (q : Queue) (ioOK : Bool) :
    Option (Effect Local Queue) :=
  match op with
  | .send blocking v =>
    if !(x.owned.tx && q.ends.tx) then none else
    if !q.ends.rx then some (.next false {x with status := .peerClosed} q) else
    if !ioOK then some (.next false {x with status := .ioError} q) else
    if q.pending.length < capacity then some (.next true {x with status := .ok} (q.push v))
    else some (noRoom blocking x q)
  | .recv blocking want =>
    if !(x.owned.rx && q.ends.rx) then none else
    if !ioOK then some (.next false {x with status := .ioError} q) else
    match q.pending with
    | [] => if q.ends.tx then some (noRoom blocking x q) else
        some (.next false {x with status := .peerClosed} q)
    | v :: tail =>
      if v.kind = want then some (.next true {x with last := some v, status := .ok} (q.pop v tail))
      else none
  | .close side =>
    if x.owned.has side && q.ends.has side then
      some (.next true {x with owned := x.owned.drop side, status := .ok} (q.close side))
    else none
  | .matches v => some (.next (x.last == some v) x q)
  | .wasClosed => some (.next (x.status == .peerClosed) x q)

def runtime (capacity : Nat) : Language.Runtime Local Op Rights Bool Queue where
  prim := raw capacity
  split mask x := some ({x with owned := x.owned.left mask}, {x with owned := x.owned.right mask})
  join _ l r := some {r with owned := l.owned.union r.owned}

end Vive.Channel

namespace Vive.AtomicLibrary

open Publish (Raw Reader Ticket)

structure Local where
  cursor : Reader := {}
  value : Nat := 0
  deriving Repr

/-- An unavailable or incoherent reads-from choice stutters. Observing an
    older, coherent store updates the cursor and takes the negative edge.
    A payload access still executes the independent raw race check. -/
def runtime (ticket : Ticket bits) : Language.Runtime Local Op Unit Nat (Raw bits) where
  prim op x g rf := match op with
    | .publish v => match Publish.publish? g v with
      | none => some (.next false x g)
      | some (_, h) => some (.next true x h)
    | .poll => match Publish.poll g x.cursor ticket rf with
      | none => some .wait
      | some (r, loan) => some (.next loan.isSome {x with cursor := r} g)
    | .read => match g.plainRead x.cursor ticket.slot with
      | .error _ => none
      | .ok v => some (.next true {x with value := v} g)
  split _ _ := some ({}, {})
  join _ _ y := some y

end Vive.AtomicLibrary

namespace Vive.ProtocolLibrary

open Language (Effect)
open Interface.Settlement (Network invoke)
open TaskProtocol.Transaction (terminal)

structure Event where
  network : Option Network := none
  cancel : Bool := false
  deriving Repr

structure Global where
  applied : Nat := 0
  receipts : List Resource.Receipt := []
  deriving Repr, DecidableEq

abbrev Local := Option Nat

def effect : Op → Local → Global → Event → Option (Effect Local Global)
  | .invoke a, some id, g, e =>
    match e.network with
    | none => some .wait
    | some reply => do
      let (b, applied) ← invoke a g.applied reply
      return .next b (some id) {g with applied}
  | .finish r, some id, g, _ =>
    some (.next true none {g with receipts := ⟨id, terminal r⟩ :: g.receipts})
  | .poll, x, g, e => some (.next (!e.cancel) x g)
  | _, _, _, _ => none

def runtime : Language.Runtime Local Op Unit Event Global where
  prim := effect
  split _ x := some (x, none)
  join _ l r := if r.isNone then some l else none

end Vive.ProtocolLibrary
