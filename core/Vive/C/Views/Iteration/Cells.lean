-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Preheader.Model

/-! The first two scoped uint64_t objects hold the current lap
    and its bound. Following them are the index and word objects
    whose values advance after each completed lap. -/
namespace Vive.C.Views.Iteration
open Scalar (Expr Lookup)

structure Memo where
  name : String
  initial : Expr
  step : UInt64
  deriving Repr, DecidableEq

structure Opening where
  gate : Preheader.Dispatch
  locals : List Memo
  deriving Repr, DecidableEq

def place (n : Nat) := Expr.load (.temp n)

def clock := Expr.binary .lt (place 0) (place 1)

def names (xs : List Memo) := "lap" :: "laps" :: xs.map Memo.name

def steps (xs : List Memo) := 1 :: 0 :: xs.map Memo.step

def put (vars : Vars) (s : Slots) (xs : List UInt64) :=
  s.extract 0 vars.length ++ (xs.map (fun x => some (.word x))).toArray

def bindName (get : Scalar.Object → α) (name : String) (x : α) :=
  fun p => if p = .outer (.name name) then x else get p

/-- A private initializer can read any preceding word in this scope. -/
def values (get : Lookup) : List Memo → Option (List UInt64)
  | [] => some []
  | m::ms => do
    let x ← value get m.initial
    return x :: (← values (bindName get m.name (some (integerCell x))) ms)

def initial (vars : Vars) (s : Slots) (count : UInt64) (xs : List Memo) : Option Slots := do
  return put vars s (0::count::(← values (lookup vars s) xs))

def Opening.pick (o : Opening) (vars : Vars) (s : Slots) : Option (String × Slots) := do
  let some n ← o.gate.toGuard.eval Preheader.standard (lookup vars s) | return (o.gate.no,s)
  return (o.gate.yes,← initial vars s n o.locals)

structure Increment where
  deltas : List UInt64
  target : String
  deriving Repr, DecidableEq

def plus (s : Slots) (i : Nat) : List UInt64 → Option (List UInt64)
  | [] => some []
  | k::rest => do return ((← readWord s i) + k) :: (← plus s (i+1) rest)

def Increment.run (op : Increment) (vars : Vars) (s : Slots) :=
  (plus s vars.length op.deltas).map (fun xs => (op.target,put vars s xs))

end Vive.C.Views.Iteration
