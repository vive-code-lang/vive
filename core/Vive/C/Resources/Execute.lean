-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Plan
import Vive.C.Resources.Payload
import Vive.C.Resources.Walk

/-! Execute an ordered destruction program on the physical value.
An owner drop clears its descriptor and records its previous
pointer and payload before descending into the next field. -/
namespace Vive.C.Resources

open Mapped.Owners (Buffer Ledger Helpers)

inductive Release where
  | owner (owner : Buffer)
  | storage (space : Allocation) (snapshot : List Payload)
  deriving DecidableEq,Repr

def Release.id : Release → Option Nat
  | .owner b => b.id
  | .storage .. => none

def Release.capacity : Release → Nat
  | .owner b => b.data.size
  | .storage a _ => a.capacity

def Release.pointer : Release → Option Nat
  | .owner b => b.pointer
  | .storage a _ => a.pointer

abbrev Trace := List Release

def reverse (visit : Payload → Option (Payload × Trace)) : List Payload → Option (List Payload × Trace)
  | [] => some ([],[])
  | h :: rest => do
    let (xs,trail) ← reverse visit rest
    let (x,last_) ← visit h
    return (x :: xs,trail ++ last_)

abbrev Handler := Nat → Payload → Option (Payload × Trace)
def absent : Handler := fun _ _ => none

def Plan.follow (free : Retire) (go : Handler) : Plan → Payload → Option (Payload × Trace)
  | .link key,v => go key v
  | .done,v => some (v,[])
  | .owner,.owner b => some (.owner .empty,[.owner b])
  | .owner,_ => none
  | .after q p,v => do
    let (next,a) ← p.follow free go v
    let (out,b) ← q.follow free go next
    return (out,a ++ b)
  | .member i p,v => do
    let xs ← v.unpack
    let (w,log) ← p.follow free go (← xs[i]?)
    return (Payload.pack (xs.set i w),log)
  | .nullable path _ child,old@(.niche key members) => do
    guard (path = key)
    let ptr ← (Payload.aggregate members).address? path
    if ptr.isNone then return (old,[])
    let (.aggregate next,log) ← child.follow free go (.aggregate members) | none
    return (.niche key next,log)
  | .nullable ..,_ => none
  | .branch t offset_ hit miss,v@(.tagged tag start fields) => do
    if t != tag then return ← miss.follow free go v
    guard (offset_ = start)
    let (.aggregate next,log) ← hit.follow free go (.aggregate fields) | none
    return (.tagged tag start next,log)
  | .branch ..,_ => none
  | .array n p,v => do
    let xs ← v.unpack
    guard (xs.length = n.getD xs.length)
    let (out,log) ← reverse (fun x => p.follow free go x) xs
    return (Payload.pack out,log)
  | .cell cast child,.cell ptr x => do
    let (item,log) ← if cast.isSome then child.follow free go x else some (x,[])
    let (_,alloc) ← free ⟨some ptr,1,1,.buffer⟩
    return (.vacant,log ++ [.storage alloc [item]])
  | .cell ..,_ => none
  | .store kind cast elem,.storage s data => do
    guard (s.kind = kind)
    let visit := cast.map fun _ x => elem.follow free go x
    let outcome ← s.dispose free data.toList visit
    return (.storage outcome.cleared .nil,outcome.events ++ [.storage outcome.allocation outcome.snapshot])
  | .store ..,_ => none

def Plan.under (p : Plan) (go : Handler) := p.follow retire go

def Plan.runBy (free : Retire) := Plan.follow free absent
def Plan.run := Plan.runBy retire

abbrev Family := Nat → Option Shape

def handler (family : Family) : Nat → Handler
  | 0 => absent
  | n+1 => fun i x => (family i).bind fun s => s.plan.under (handler family n) x

def freeStorage (l : Ledger) (space : Allocation) : Ledger :=
  {l with held := l.held-space.capacity, events := l.events.push (.free space.pointer)}

def Release.record (api : Helpers) (l : Ledger) : Release → Option Ledger
  | .storage a _ => some (freeStorage l a)
  | .owner b => do
    let (empty,book) ← api.drop l b
    guard (empty = .empty)
    return book

def Trace.replay (api : Helpers) (l : Ledger) (xs : Trace) : Option Ledger :=
  xs.foldlM (Release.record api) l

def Plan.execute (api : Helpers) (p : Plan) (v : Payload) (before : Ledger) (free : Retire := retire) (go : Handler := absent) :=
  (p.follow free go v).bind fun (cleared,log) => (Trace.replay api before log).map (cleared,·)

end Vive.C.Resources
