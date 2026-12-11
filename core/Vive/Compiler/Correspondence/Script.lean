-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands.Plan
import Vive.Core.SourceScope
import Vive.Source.Syntax
import Vive.Surface.Frame.Observations

/-! A resolved lexical script keeps named continuations and records
    operand reads, predicates and counts before physical placement. -/
namespace Vive.Compiler.Correspondence.Frame
open Core

structure WordUse where
  operator : String
  wrapping : Bool
  left : Arg
  right : Arg
  result : Nat
  start : Nat
  stop : Nat
  refusal : Option Nat
  framed : Bool := true
  deriving Inhabited

structure ReadUse where
  place : Nat
  saved : Nat
  start : Nat
  stop : Nat
  deriving Inhabited

structure Lifetime where
  source : Arg
  saved : Arg
  start : Nat
  stop : Nat

namespace Lifetime

/-- Reading a projected value directly or issuing a reference to it. -/
inductive Access where
  | field
  | loan
  deriving DecidableEq, Repr

inductive Mode where
  | value
  | selected (kind : Access) (path : Core.PlacePath)

end Lifetime

abbrev Route := Surface.Frame.BooleanContext Nat

/-- Lexical short circuit. An unneeded operand is skipped. -/
def destination : Route → Bool → Nat
  | .result yes no, value => if value then yes else no
  | .negate outer, value => destination outer (!value)
  | .both rhs outer, value => if value then rhs else destination outer false
  | .either rhs outer, value => if value then destination outer true else rhs

structure Predicate where
  operator : String
  negate : Bool
  left : Arg
  right : Arg
  site : Nat
  alternatives : Route
  destination : Option Nat
  deriving Inhabited

/-- Named continuations express fallthrough, refusal or a jump to a label.
    The action has resolved operands, but has no physical successor PC. -/
inductive Statement where
  | halt (ok : Bool)
  | fault
  | jump (label : String)
  | effect (op : Op) (edge : Check.Continuation)
  deriving Inhabited

structure Script where
  frame : Proc
  forms : Array Statement
  products : Check.PlaceOperands.Plan
  scope : ProcedureScope
  calculations : List WordUse
  reads : List ReadUse := []
  loans : List ReadUse := []
  predicates : List Predicate := []
  counts : List Surface.Frame.CountLoop := []
  literals : Std.HashMap String Vive.Source.Declaration := {}
  /-- Lexical exclusive children in the order of their lowered bounds. -/
  children : List String := []

def Script.childBounds? (s : Script) (d : Proc) (name : String) : Option ChildWindow := do
  d.childWindows[← s.children.idxOf? name]?

def Script.next (s : Script) (i : Nat) (ok : Bool) (edge : Check.Continuation) : Option Nat :=
  match edge with
  | .next => some (i+1)
  | .propagate => if ok then some (i+1) else s.forms.findIdx? (· matches .halt false)
  | .otherwise label => if ok then some (i+1) else s.frame.labels.lookup label
  | .target label => s.frame.labels.lookup label
  | .branch yes no => s.frame.labels.lookup (if ok then yes else no)

def Script.fetch (s : Script) (i : Nat) : Option Instr := do
  match ← s.forms[i]? with
  | .halt ok => return .ret ok
  | .fault => return .fault
  | .jump dest => return .jump (← s.frame.labels.lookup dest)
  | .effect op edge => return .step op (← s.next i true edge) (← s.next i false edge)

end Vive.Compiler.Correspondence.Frame
