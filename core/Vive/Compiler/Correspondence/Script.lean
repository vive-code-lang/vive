-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Core.Check.Operands
import Vive.Core.Check.PlaceOperands.Plan
import Vive.Core.DeferredIndex
import Vive.Core.FieldProjection
import Vive.Core.SourceScope
import Vive.Core.ValueInputs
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
  result : Arg
  start : Nat
  stop : Nat
  refusal : Option Nat
  deriving Inhabited

structure ReadUse where
  place : Nat
  saved : Nat
  start : Nat
  stop : Nat
  deriving Inhabited, DecidableEq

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

inductive Choice where
  | next (pc : Nat)
  | word (operand : Arg)
  deriving Inhabited, DecidableEq

/-- Destinations of one lexical predicate. The condition tree separately
    records which operands a short-circuit expression demands. -/
structure Route (α : Type) where
  result ::
  yes : α
  no : α
  deriving Inhabited

def destination (r : Route α) (value : Bool) := if value then r.yes else r.no

structure Predicate where
  operator : String
  negate : Bool
  left : Arg
  right : Arg
  site : Nat
  alternatives : Route Choice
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

/-- Control enters any renewed field loans at the label. The authored
    instruction that uses the operands begins after those loans. -/
def operationStart (d : Proc) (first : Nat) : Nat := Id.run do
  let mut pos := first
  for line in d.body[pos:] do
    let .text ("borrow.place" :: field :: _) := line.content | break
    unless FieldProjection.isActual field do break
    pos := pos + 1
  return pos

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
  /-- First matching label, shared by edge, loop and lexical marker checks. -/
  labels : {index // index = Analysis.Associations.ofList frame.labels} := ⟨_,rfl⟩
  /-- Staged arguments have distinct body and publication layouts. -/
  operands : Thunk {s // s = Check.OperandScope.ofProc (ValueInputs.bodyScope frame)} :=
    deferredIndex fun _ => ⟨_,rfl⟩
  publicSlots : Thunk {s // s = Check.OperandScope.ofProc frame} :=
    deferredIndex fun _ => ⟨_,rfl⟩

def Script.childBounds? (s : Script) (d : Proc) (name : String) : Option ChildWindow := do
  d.childWindows[← s.children.idxOf? name]?

/-- Bind symbolic edges once for the whole command stream. -/
structure Script.Reader where
  frame : Proc
  forms : Array Statement
  labels : Analysis.Associations String Nat
  refusal : Option Nat

def refusalExit? (forms : Array Statement) : Option Nat :=
  if forms.back?.any (· matches .halt false) then some (forms.size-1) else none

def Script.reader (s : Script) : Script.Reader :=
  ⟨s.frame, s.forms, s.labels.val, refusalExit? s.forms⟩

def Script.Reader.next (r : Script.Reader) (i : Nat) (ok : Bool) (edge : Check.Continuation) : Option Nat :=
  match edge with
  | .next => some (i+1)
  | .propagate => if ok then some (i+1) else r.refusal
  | .otherwise label => if ok then some (i+1) else r.labels.lookup label
  | .target label => r.labels.lookup label
  | .branch yes no => r.labels.lookup (if ok then yes else no)

def Script.Reader.fetch (r : Script.Reader) (i : Nat) : Option Instr := do
  match ← r.forms[i]? with
  | .halt ok => return .ret ok
  | .fault => return .fault
  | .jump dest => return .jump (← r.labels.lookup dest)
  | .effect op edge => return .step op (← r.next i true edge) (← r.next i false edge)

abbrev Script.next (s : Script) := s.reader.next
abbrev Script.fetch (s : Script) := s.reader.fetch

end Vive.Compiler.Correspondence.Frame
