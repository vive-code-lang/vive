-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Variables
import Vive.C.Scalar.Motion.Formula

/-! Loop-invariant and strength-reduced local words in a C scope.
    The initializer creates fresh cells after the worker's ordinary
    objects. Updates and reloads use those same cells, which belong
    to the activation saved when an inner worker is called. -/
namespace Vive.C.Views.Motion
open Scalar (Place Expr Store Address)

def ordinal : Place → Option Nat
  | .name id => match id.splitOn "_motion_word_" with
    | [_,num] => num.toNat?
    | _ => none
  | _ => none

def place (scope : String) (i : Nat) := Place.name s!"{scope}_motion_word_{i}"

def address (vars : Vars) (p : Place) :=
  match ordinal p with
  | some i => vars.length + i
  | none => (number? vars p).getD vars.length

/-- The arithmetic in a motion preheader reads declared uint64_t
    objects. The local objects occupy the tail of the activation. -/
def store (vars : Vars) (s : Slots) : Store := fun i =>
  if i < vars.length then (readWord s i).map (fun w => integerCell w)
  else some ⟨.u64,(readWord s i).map (fun w => (w.toNat : Int)),true⟩

def load (vars : Vars) (s : Slots) := (Scalar.State.enter [] (store vars s)).lookup (address vars)

structure Write where
  key : Place
  rhs : Expr
  deriving DecidableEq, Repr

def Write.action (x : Write) := Scalar.Action.assign (.outer x.key) x.rhs

def Write.apply (x : Write) (vars : Vars) (s : Slots) : Option Slots := do
  let i := address vars x.key
  guard (i < s.size)
  let v ← value (load vars s) x.rhs
  return s.set! i (some (.word v))

structure Batch where
  scope : String
  count : Nat
  start : Bool
  writes : List Write
  target : String
  deriving DecidableEq, Repr

def Batch.initial (b : Batch) (vars : Vars) (s : Slots) :=
  if b.start then s.extract 0 vars.length ++ Array.replicate b.count none else s

def Batch.run (b : Batch) (vars : Vars) (s : Slots) :=
  b.writes.foldlM (fun st x => x.apply vars st) (b.initial vars s)

def Batch.step (b : Batch) (vars : Vars) (s : Slots) := (b.run vars s).map (b.target,·)

structure Use where
  dst : Place
  key : Place
  target : String
  deriving DecidableEq, Repr

def Use.step (u : Use) (vars : Vars) (s : Slots) : Option (String × Slots) := do
  let v ← readWord s (address vars u.key)
  return (u.target,← putWord vars s u.dst v)

end Vive.C.Views.Motion
