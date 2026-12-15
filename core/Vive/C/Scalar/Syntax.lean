-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Operators
import Vive.Core.IR.WordEquality

/-! Typed scalar C expressions, transfers and labeled workers.
    A fragment carries its local declaration types and ends at a label. -/
namespace Vive.C.Scalar

inductive Place where
  | name (id : String)
  | deref (base : Place)
  | field (base : Place) (id : String)
  deriving DecidableEq, Repr, Hashable

/-- A pointer binding denotes its referent, a value binding its own cell. -/
abbrev Place.declared (name : String) (pointer : Bool) : Place :=
  if pointer then .deref (.name name) else .name name

/-- Resolve a whole declaration, preserving whether the place names the cell
    or dereferences the declared pointer. -/
@[inline] def Place.whole? (p : Place) (find : String → Bool → Option α) :=
  match p with
  | .name id => find id false
  | .deref (.name id) => find id true
  | _ => none

inductive Object where
  | outer (p : Place)
  | temp (i : Nat)
  deriving DecidableEq, Repr

structure Variable where
  ty : CType
  name : String
  pointer : Bool := false
  deriving DecidableEq, Repr

def Variable.place (v : Variable) : Place := .declared v.name v.pointer

namespace WordHelper
open Core.IR (WordWidth LaneOp LaneWidth)

inductive Kind where
  | shift (w : WordWidth)
  | packed (op : LaneOp) (w : LaneWidth)
  deriving DecidableEq, Repr

abbrev Key := String × Kind

end WordHelper

/-- Values after initialization of an immutable C array. -/
structure Table where
  ty : CType
  elements : Array Int
  deriving DecidableEq, Repr

inductive Expr where
  | load (src : Object)
  | literal (ty : CType) (n : Int)
  | cast (ty : CType) (x : Expr)
  | unary (op : Unary) (x : Expr)
  | binary (op : Binary) (x y : Expr)
  | andAlso (x y : Expr)
  | orElse (x y : Expr)
  | cond (c yes no : Expr)
  | compileTime (term : Expr)
  | unpredictable (term : Expr)
  | elementwise (greater : Bool) (left right : Expr)
  | wordSelect (test yes no : Expr)
  | builtinCount (fn : Counter) (value : Expr)
  | wordCount (fn : Counter) (value : Expr)
  | wordExtreme (greater : Bool) (left right : Expr)
  | wordLanes (op : Core.IR.LaneOp) (width : Core.IR.LaneWidth) (left right : Expr)
  | index (table : Table) (atIndex : Expr)
  deriving DecidableEq, Repr

inductive Action where
  | initializeConst (localIndex : Nat) (expr : Expr)
  | assign (dst : Object) (expr : Expr)
  | branch (test : Expr) (label : String)
  | overflow (op : Builtin) (x y : Expr) (dst : Object) (label : String)
  deriving DecidableEq, Repr

structure Fragment where
  declarations : List CType
  body : List Action
  next : String
  deriving DecidableEq, Repr

structure Actual where
  place : Place
  pointer : Bool
  deriving DecidableEq, Repr

structure Invocation (A : Type := Actual) where
  symbol : String
  args : List A
  yes : String
  no : String
  deriving DecidableEq, Repr

def Invocation.exit (site : Invocation A) (ok : Bool) := if ok then site.yes else site.no

inductive Block where
  | call (site : Invocation)
  | transfer (fragment : Fragment)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

/-- A parsed worker whose labels carry blocks in the selected statement grammar. -/
structure Worker (B : Type := Block) (V : Type := Variable) where
  name : String
  params : List V
  locals : List V
  entry : String
  blocks : List (String × B)
  helpers : List WordHelper.Key := []
  deriving DecidableEq, Repr

def Worker.vars (w : Worker B V) := w.params ++ w.locals
def Worker.fetch (w : Worker B V) (label : String) := w.blocks.lookup label

end Vive.C.Scalar
