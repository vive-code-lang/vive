-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Syntax

/-!
# Control and lexical scope of typed C statements

Named C labels and synthetic continuation labels inhabit disjoint
namespaces. A nested declaration acquires a distinct automatic cell
even if another block binds the same spelling. Only the current
lexical scope contributes to name resolution.
-/
namespace Vive.C.Storage

structure Binding where
  name : String
  ty : Ty
  index : Nat
  readOnly : Bool
  table : Option (Array UInt8) := none
  deriving DecidableEq, Repr

abbrev Bindings := List Binding

namespace Control

structure Declaration where
  name : String
  ty : Ty
  init : Option Term
  readOnly : Bool
  table : Option (Array UInt8) := none

inductive Statement (α : Type) where
  | nil
  | seq (head tail : Statement α)
  | mark (label : String)
  | native (op : α)
  | declare (decl : Declaration)
  | act (action : Action)
  | finish (dest : Destination)
  | scope (body : Statement α)
  | choose (test : Term) (yes no : Statement α)
  | repeat_ (test : Option Term) (before : Bool) (body increment : Statement α)
  | leave (again : Bool)

inductive Instruction (α : Type) where
  | fallthrough (ops : List Action)
  | native (body : α)
  | finish (dest : Destination)

structure Line (α : Type) where
  label : String
  visible : Bindings
  fresh : Option Nat
  op : Instruction α

structure Builder (α : Type) where
  count : Nat := 0
  temps : Nat := 0
  lines : List (Line α) := []

abbrev Generate (α β : Type) := StateT (Builder α) Option β

private def fresh : Generate α String := do
  let s ← get
  set {s with count := s.count+1}
  return "%" ++ toString s.count

private def emit (seen : Bindings) (op : Instruction α) (id : Option Nat := none) (label : Option String := none) :
    Generate α Unit := do
  let name ← match label with | some name => pure name | none => fresh
  modify fun s => {s with lines := ⟨name,seen,id,op⟩::s.lines}

private def mark (seen : Bindings) (label : String) : Generate α Unit :=
  emit seen (.fallthrough []) none (some label)

private structure Loop where
  next : String
  exit : String

private def declaration (seen : Bindings) (d : Declaration) : Generate α Bindings := do
  let id := (← get).temps
  modify fun b => {b with temps := id+1}
  let v := Binding.mk d.name d.ty id false d.table
  let actions := d.init.toList.map (Action.assign (.name d.name))
  emit (v::seen) (.fallthrough actions) (some id)
  return {v with readOnly := d.readOnly}::seen

private def generate (ctx : Option Loop) (seen : Bindings) : Statement α → Generate α Bindings
  | .nil => pure seen
  | .seq h t => do generate ctx (← generate ctx seen h) t
  | .mark label => do mark seen label; return seen
  | .native op => do emit seen (.native op); return seen
  | .declare d => declaration seen d
  | .act op => do emit seen (.fallthrough [op]); return seen
  | .finish dst => do emit seen (.finish dst); return seen
  | .scope body => do
    let _ ← generate ctx seen body
    return seen
  | .leave again => do
    let loop ← liftM ctx
    emit seen (.finish (.label (if again then loop.next else loop.exit)))
    return seen
  | .choose test yes no => do
    let positive ← fresh
    let stop ← fresh
    emit seen (.fallthrough [.branch test positive])
    let _ ← generate ctx seen no
    emit seen (.finish (.label stop))
    mark seen positive
    let _ ← generate ctx seen yes
    mark seen stop
    return seen
  | .repeat_ test before body inc => do
    let start ← fresh
    let step ← fresh
    let check ← fresh
    let stop ← fresh
    if before then emit seen (.finish (.label check))
    mark seen start
    let _ ← generate (some ⟨step,stop⟩) seen body
    mark seen step
    let _ ← generate ctx seen inc
    mark seen check
    if let some cond := test then emit seen (.fallthrough [.branch cond start])
    else emit seen (.finish (.label start))
    mark seen stop
    return seen

/-- Each produced line records exactly the bindings that are in scope
at its occurrence. The first line for a declaration resets its lifetime. -/
def lower (tree : Statement α) : Option (Nat × List (Line α)) := do
  let (_,s) ← generate none [] tree {}
  return (s.temps,s.lines.reverse)

end Control
end Vive.C.Storage
