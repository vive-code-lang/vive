-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Projection
import Vive.C.Mapped.Owners.Syntax
import Vive.C.Scalar.Ordered.Guard
import Vive.Core.IR.Word

/-! Storage and control flow of C workers using borrowed records
and automatic products. Parameters use declaration order, and
locals take the index given by their C names. A borrowed record is a
pointer. An automatic product holds its fields in the worker frame. -/
namespace Vive.C.Mapped.Body

open Vive.Core.IR (Arg Cmp)

structure Products where
  declarations : List String := []
  entries : List (String × RecordShape String) := []

inductive CType where
  | fixed (rep : Core.IntRep)
  | owner | vector
  | word | flag | text | sequence | object (name : String)
  | product (alias : String) (shape : RecordShape String)
  deriving DecidableEq, Repr

abbrev CType.u32 := CType.fixed ⟨false,.u32⟩

def CType.integer (r : Core.IntRep) : CType :=
  if r == Core.IntDomain.word.rep then .word else .fixed r

def CType.scalar (t : Scalar.CType) : Option CType := match t with
  | .boolean => some .flag
  | .fixed r => some (.integer r)
  | _ => none

structure Variable where
  slot : Nat
  name : String
  ty : CType
  pointer : Bool
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Scalar.Place := .declared v.name v.pointer

abbrev Vars := List Variable

def Vars.id? (vs : Vars) (p : Scalar.Place) : Option Nat :=
  p.whole? fun name pointer =>
    (Id.run <| vs.findM? fun v => v.pointer == pointer && v.name == name).map Variable.slot

def Vars.slot? (vs : Vars) (i : Nat) := Id.run <| vs.findM? (·.slot == i)
def Vars.type? (vs : Vars) (i : Nat) := (vs.slot? i).map Variable.ty

inductive Expr where
  | mask32 (slot : Nat) (mask : UInt64)
  | value (x : Arg)
  | tag (src : Nat)
  | fromFlag (src : Nat)
  | literal (value : Bool)
  | different (x y : Nat)
  | predicate (term : Scalar.Expr)
  | numeric (term : Scalar.Expr)
  | field (src : Nat) (p : Projection)
  | item (src : Nat) (elem : Element) (at_ : Arg)
  | length (src : Nat)
  | member (src : Nat) (path : List Nat)
  | wrap (src depth : Nat) (paths : List (List Nat))
  deriving Repr, DecidableEq

def Expr.assigned (ty : CType) (term : Scalar.Expr) : Expr := match ty with
  | .flag => .predicate term
  | .fixed r => .numeric (.cast (.fixed r) term)
  | _ => .numeric term

inductive Test where
  | cmp (op : Cmp) (x y : Arg)
  | flagEq (x y : Nat)
  | equal (x y : Nat)
  deriving Repr, DecidableEq

inductive Passing where
  | value | address | temporary
  deriving Repr, DecidableEq

structure Actual where
  slot : Nat
  mode : Passing
  deriving Repr, DecidableEq

def Actual.pointer (a : Actual) := a.mode != .value

/-- A compound literal has its own address. Only an alias can change
    the caller's original cell. -/
def Actual.writes (a : Actual) := a.mode == .address

structure Invocation where
  symbol : String
  args : List Actual
  yes : String
  no : String
  fault? : Option String := none
  deriving Repr, DecidableEq

structure ProductMove where
  pack : Bool
  object : Nat
  fields : List Nat
  first : Nat
  deriving DecidableEq, Repr

structure Walk where
  down : Bool
  step : UInt64
  nonzero : step ≠ 0
  relation : Core.IR.WordRelation
  post : Bool
  deriving Repr, DecidableEq

inductive Window where
  | capacity (scale : UInt64)
  | stride (walk : Walk)
  deriving Repr, DecidableEq

structure Gate where
  counter : Nat
  limit : Core.IR.Arg
  minimum : UInt64
  views : List Nat
  window : Window
  deriving Repr, DecidableEq

def Gate.postCount (g : Gate) := match g.window with
  | .capacity _ => false
  | .stride w => w.post

def Gate.scale (g : Gate) := match g.window with
  | .capacity n => n
  | .stride _ => 1

def Gate.delta (g : Gate) := match g.window with
  | .capacity _ => 1
  | .stride w => if w.down then 0-w.step else w.step

def Gate.relation (g : Gate) := match g.window with
  | .capacity _ => Core.IR.WordRelation.less
  | .stride w => w.relation

def Gate.compares (g : Gate) (pass : Bool) : Test → Prop
  | .cmp cmp a b =>
    (a = .reg g.counter ∧ b = g.limit ∧ cmp.edge pass = g.relation) ∨
    (b = .reg g.counter ∧ a = g.limit ∧ (cmp.edge pass).flip = g.relation)
  | _ => False
instance : Decidable (Gate.compares g pass test) := by cases test <;> unfold Gate.compares <;> infer_instance

structure Branch where
  test : Test
  yes : String
  no : String
  deriving Repr, DecidableEq

abbrev Updates := List (Nat × Scalar.Expr)

structure Iteration where
  lap : Nat
  laps : Nat
  initial : Updates
  advance : Updates
  deriving Repr, DecidableEq

structure Region where
  gate : Gate
  iteration : Option Iteration
  slow : Branch
  fast : Branch
  continuesOnTrue : Bool
  deriving Repr, DecidableEq

inductive Block where
  | owner (op : Owners.Operation)
  | ordered (region : Region) (entry : Bool)
  | guarded (region : Region) (cold hot : Block)
  | extract (src first : Nat) (fields : List Nat) (next : String) (miss : Option (Nat × String))
  | inject (dst tag first : Nat) (fields : List Nat) (next : String)
  | product (op : ProductMove) (next : String)
  | ret (ok : Bool)
  | jump (target : String)
  | fragment (part : Scalar.Fragment)
  | assign (dst : Nat) (value : Expr) (next : String)
  | get (dst src : Nat) (elem : Element) (index : Arg) (yes no : String)
  | branch (test : Test) (yes no : String)
  | call (args : Invocation)
  | negative (drops : List (Nat × String))
  deriving DecidableEq, Repr

abbrev Function := Scalar.Worker Block Variable

end Vive.C.Mapped.Body
