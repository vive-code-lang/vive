-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Projection
import Vive.C.Scalar.Worker
import Vive.Core.IR.Word

/-! Storage and control flow in the subset of C used by immutable
record workers. Parameters use their declaration order and locals their numbered C names. A record
value is a pointer and a restricted formal can itself point to a
record-pointer variable. -/
namespace Vive.C.Mapped.Body

open Vive.Core.IR (Arg Cmp)

inductive CType where
  | word | flag | text | sequence | object (name : String)
  deriving DecidableEq, Repr

structure Variable where
  slot : Nat
  name : String
  ty : CType
  pointer : Bool
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Scalar.Place :=
  if v.pointer then .deref (.name v.name) else .name v.name

abbrev Vars := List Variable

def Vars.id? (vs : Vars) (p : Scalar.Place) := (vs.find? (fun v => v.place == p)).map Variable.slot
def Vars.slot? (vs : Vars) (i : Nat) := vs.find? (·.slot == i)
def Vars.type? (vs : Vars) (i : Nat) := (vs.slot? i).map Variable.ty

inductive Expr where
  | value (x : Arg)
  | fromFlag (src : Nat)
  | literal (value : Bool)
  | different (x y : Nat)
  | numeric (term : Scalar.Expr)
  | field (src : Nat) (p : Projection)
  | item (src : Nat) (elem : Element) (at_ : Arg)
  | length (src : Nat)
  deriving Repr, DecidableEq

inductive Test where
  | cmp (op : Cmp) (x y : Arg)
  | flagEq (x y : Nat)
  | equal (x y : Nat)
  deriving Repr, DecidableEq

structure Actual where
  slot : Nat
  pointer : Bool
  deriving Repr, DecidableEq

structure Invocation where
  symbol : String
  args : List Actual
  yes : String
  no : String
  deriving Repr, DecidableEq

inductive Block where
  | ret (ok : Bool)
  | jump (target : String)
  | fragment (part : Scalar.Fragment)
  | assign (dst : Nat) (value : Expr) (next : String)
  | get (dst src : Nat) (elem : Element) (index : Arg) (yes no : String)
  | branch (test : Test) (yes no : String)
  | call (args : Invocation)
  deriving DecidableEq, Repr

abbrev Function := Scalar.Worker Block Variable

end Vive.C.Mapped.Body
