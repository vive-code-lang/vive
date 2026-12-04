-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program
import Vive.C.Floating.Adapter

/-!
# Mixed IEEE and word workers with ordinary calls

The call and return blocks use the scalar C activation stack. Each
invocation resolves its symbol in the actual translation unit,
transfers by-value inputs and referenced objects, and retains the
caller's private store. The selected continuation restores pointer
updates at the matching addresses. Parsing the public definition
and running its chosen worker uses this same symbol lookup.
-/

namespace Vive.C.Floating

namespace Program

open Scalar (Exit Store Status)
open Scalar.Program (enterWith finish)

abbrev State := Scalar.Program.State Block
abbrev Saved := Scalar.Program.Saved Block
abbrev Resolver := String → Option Worker

def resolve (texts : List String) : Resolver := Scalar.Worker.resolveWith Parser.parseWorker texts

def continueWith (w : Worker) (parents : List Saved) : Status → State
  | .running next => .running w next parents
  | .returned flag store => finish flag store parents
  | .undefined => .undefined

abbrev enter (target : Option Worker) (site : WorkerCall) (w : Worker) (store : Store) (parents : List Saved) :=
  enterWith target site.toInvocation w store parents site.supply

def step (find : Resolver) (host : Platform) : State → State
  | .running w s parents =>
    match w.fetch s.label with
    | some (.call site) => enter (find site.symbol) site w s.store parents
    | _ => continueWith w parents (Worker.step w host w.address s)
  | stopped => stopped

def run (find : Resolver) (host : Platform) : Nat → State → State
  | n+1, s@(.running ..) => run find host n (step find host s)
  | _, state => state

def worker (find : Resolver) (host : Platform) (w : Worker) (store : Store) (fuel : Nat) : Status :=
  (run find host fuel (.running w ⟨w.entry, store⟩ [])).view

def invoke (find : Resolver) (a : Adapter) (control : Bool) (host : Platform) (xs : List Int)
    (dst : Nat) (caller : Store) (fuel : Nat) : Status :=
  if a.permits control then
    match find a.call.target with
    | none => .undefined
    | some w =>
      match a.call.start w xs caller with
      | .error result => result
      | .ok initial => a.call.finish dst caller (worker find host w initial fuel)
  else .returned false caller

def export_ (texts : List String) (wrapper : String) (control : Bool) (host : Platform) (xs : List Int)
    (dst : Nat) (caller : Store) (fuel : Nat) : Status :=
  match Parser.parseAdapter wrapper with
  | some a => invoke (resolve texts) a control host xs dst caller fuel
  | none => .undefined

end Program

end Vive.C.Floating
