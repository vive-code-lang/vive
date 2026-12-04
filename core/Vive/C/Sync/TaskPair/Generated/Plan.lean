-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Code
import Vive.C.Sync.TaskPair.Graph

/-! For each input class, follow the actual C launch and check both terminal payloads, including the union tags. Close the paired graph under every primitive selection. Validate allocation refusal, launch refusal and the two cleanup paths through the public worker’s private return. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}

def reader (p : Program) : Reader TestHead where
  send := fun h r => (Native.post p h r).map (·,0)
  terminal := Native.endpoint
  live := by
    intro h r k eq
    cases h <;> first | rfl | contradiction

def actors (p : Native.Pair W V) := Joined.Network.Team.mk p.left p.right
def pair (t : Team (Native.Head W V)) := Native.Pair.mk t.left t.right

def result (c : Config) (z : Bool) : Team TestHead :=
  let ret := fun v => Native.Head.ret ⟨.success,[.word (param z),.word Native.first,.word (tag z),.word v]⟩
  ⟨ret (param z),ret (c.sibling z)⟩

def tail_ (p : Program) (start : Cursor Term Nat) := (Native.seek p Native.symbols (Native.cost p) start).bind (Native.posts p · retiring)
abbrev returned (z : Bool) (v : Option Term) := Native.Head.ret (ending (param z) v : Return Term Nat)

structure PlanAt (p : Program) (sym : String) (c : Config) (z : Bool) where
  initial : TestHead
  entered : open_ p Native.symbols (Native.cost p) sym (param z) = some initial
  refusal : Native.posts p initial Recipe.denial = some (returned z none)
  fork : Branch Term Nat
  prefix_ : Native.posts p initial opening = some (.fork fork)
  declined : tail_ p fork.decline = some (returned z (some (param z)))
  team : TestPair
  active : Native.startPair p (branch z) (Native.cost p) fork = some team
  closure : (reader p).Closure (result c z) (start z (actors team))
  next_ : Cursor Term Nat
  joined : Native.rejoin fork (pair (result c z)) = some next_
  done_ : tail_ p next_ = some (returned z (some (c.expression z)))

def check (p : Program) (sym : String) (c : Config) (z : Bool) : Core.Result (PlanAt p sym c z) := do
  match begin_ : open_ p Native.symbols (Native.cost p) sym (param z) with
  | none => throw "expected the task caller with one input and one result"
  | some initial =>
    if denied_ : Native.posts p initial Recipe.denial = some (returned z none) then
      match beginFork : Native.posts p initial opening with
      | some (.fork fork) =>
        if no : tail_ p fork.decline = some (returned z (some (param z))) then
          match active : Native.startPair p (branch z) (Native.cost p) fork with
          | none => throw "expected two job launches"
          | some team =>
            let last := result c z
            let some closure := (reader p).close? last (start z (actors team)) (Native.cost p)
              | throw "expected a signal, polls, and the two terminal tagged job results"
            match merged : Native.rejoin fork (pair last) with
            | none => throw "expected the two completed jobs to rejoin"
            | some next_ =>
              if fin : tail_ p next_ = some (returned z (some (c.expression z))) then
                return ⟨initial,begin_,denied_,fork,beginFork,no,team,active,closure,next_,merged,fin⟩
              throw "expected the caller to sum both results and release the token"
        else throw "expected the caller to recover its original job after a declined launch"
      | _ => throw "expected an allocated and cloned token at the fork"
    else throw "expected token allocation refusal to propagate"

abbrev Plan (p : Program) (sym : String) (c : Config) := ∀ z, PlanAt p sym c z

def certify (p : Program) (sym : String) (c : Config) : Core.Result (Plan p sym c) := do
  let quiet ← check p sym c false
  let waiting ← check p sym c true
  return fun | false => quiet | true => waiting

end Vive.C.Sync.TaskPair.Generated
