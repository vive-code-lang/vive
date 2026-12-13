-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Tuple.Parser
import Vive.C.Scalar.Shared.Entry
import Vive.Core.ByteRanges.View

/-!
# Execution of a parsed public word wrapper

The worker directly borrows the wrapper's staged results. The
wrapper then publishes to the caller's objects. Result pointers carry flat 64-bit byte addresses.
The caller supplies live writable objects at their declared addresses.
The two runtime predicates use the matching ByteRanges equations.
-/

namespace Vive.C.Scalar
open Core.ByteRanges (valid overlapOffset resultAt)

abbrev Destinations := Nat → UInt64

def RangeTest.passes (dst : Destinations) : RangeTest → Bool
  | .valid i => Core.ByteRanges.valid (resultAt (dst i))
  | .apart i j => !overlapOffset (resultAt (dst i)) (resultAt (dst j))

inductive TupleResult where
  | running (state : Exit)
  | returned (ok : Bool) (fields : Option (List Int)) (store : Store)
  | refused (fields : List Int) (store : Store)
  | undefined

namespace TupleAdapter

abbrev count (a : TupleAdapter) := a.outputs.length
abbrev byValue (a : TupleAdapter) := a.resultType.isSome
def lookup (a : TupleAdapter) (xs : List Int) : Lookup := lookupInputs a.inputs xs
abbrev Calls (a : TupleAdapter) (w : Worker B) :=
  a.target = w.name ∧ w.params.map Variable.mode = a.inputs.map Variable.mode ++ List.replicate a.count (.u64,true)

def refused (a : TupleAdapter) (caller : Store) : TupleResult :=
  .returned false (a.resultType.map fun _ => List.replicate a.count 0) caller

/-- The locals passed by address immediately follow the inputs in
the worker frame. The initializer and stores use their values in order. -/
def read (work : Store) (i : Nat) : Option Int := do
  let cell ← work i
  guard (cell.ty == .u64)
  return CType.u64.convert (← cell.contents)

def fields (a : TupleAdapter) (work : Store) : Option (List Int) :=
  (List.range' a.inputs.length a.count).mapM (read work)

def copy (dst : Destinations) (caller : Store) (start : Nat) : List Int → Option Store
  | [] => some caller
  | x::xs => do
    let i := (dst start).toNat
    let cell ← caller i
    guard (cell.ty == .u64 && cell.writable)
    copy dst (put caller i ⟨.u64,some x,true⟩) (start+1) xs

def publish (byValue : Bool) (dst : Destinations) (caller : Store) (values : List Int) : TupleResult :=
  if byValue then .returned true (some values) caller
  else match copy dst caller 0 values with
    | some updated => .returned true none updated
    | none => .undefined

def success (a : TupleAdapter) (dst : Destinations) (caller : Store) (values : List Int) : TupleResult :=
  publish a.byValue dst caller values

def finish (a : TupleAdapter) (dst : Destinations) (caller : Store) : Status → TupleResult
  | .running state => .running state
  | .returned false _ => a.refused caller
  | .returned true work =>
    match a.fields work with
    | some values => a.success dst caller values
    | none => .undefined
  | .undefined => .undefined

def start (a : TupleAdapter) (w : Worker B) (xs : List Int) (dst : Destinations) (caller : Store) : Except TupleResult Store :=
  if a.Calls w then
    match admitted (a.lookup xs) a.checks with
    | none => .error .undefined
    | some false => .error (a.refused caller)
    | some true =>
      if a.ranges.all (·.passes dst) then .ok (w.storage xs) else .error (a.refused caller)
  else .error .undefined

def invoke (a : TupleAdapter) (w : Worker) (xs : List Int) (dst : Destinations) (caller : Store)
    (fuel : Nat) (texts : List String := []) (read := Worker.resolve texts) : TupleResult :=
  match a.start w xs dst caller with
  | .error end_ => end_
  | .ok values => a.finish dst caller (Shared.work texts w fuel values read)

end TupleAdapter

def runTuple (wrapper worker : String) (xs : List Int) (dst : Destinations) (caller : Store)
    (fuel : Nat) (texts : List String := []) : TupleResult :=
  match Parser.Tuple.parse wrapper, Parser.parseWorker worker with
  | some a, some w => a.invoke w xs dst caller fuel texts
  | _, _ => .undefined

/-- Resolve the public entry's actual target from the preprocessed
    unit, then use the same physical resolver for its nested calls. -/
def tupleCall (defs : List String) (xs : List Int) (dst : Destinations) (caller : Store) (fuel : Nat) : TupleResult :=
  match defs.getLast?.bind Parser.Tuple.parse with
  | none => .undefined
  | some a =>
    match Worker.physical defs a.target with
    | none => .undefined
    | some w => a.invoke w xs dst caller fuel defs (Worker.physical defs)

end Vive.C.Scalar
