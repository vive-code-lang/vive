-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder
import Vive.Core.Check.Ordinals
import Vive.Core.KeyLower.SourceGraph

/-! Discover the concrete structural-key workers needed by reachable
    instructions, and number dependencies before their callers. -/
namespace Vive.Core.KeyLower.Requests

abbrev Key := Keys.Kind × Ty

def dependencies (records : List Record) (key : Key) : Result (List Key) := do
  let (kind,t) := key
  if let some read := kind.borrowed? t then return [(read,t)]
  if kind == .hashRef then return [(.foldRef,t)]
  match t with
  | .word | .octet | .integer _ | .owner => return []
  | .named name args =>
    let some record := findDecl? records Record.name name | throw s!"unknown record '{name}'"
    let fields := if kind == .compareRef then record.orderFieldsAt args else record.fieldsAt args
    return fields.map fun f => (kind,f.ty)
  | _ => throw s!"unresolved key type '{t.spelling}'"

def argument (proc : CheckedProc) (bindings : List (String × Ty)) (kind : Keys.Kind) (slot : Nat)
    (read : Check.Ordinals proc.decl := .direct proc.decl) : Result Key := do
  let ty := (read.val slot).ty.subst bindings
  if kind.isBorrowedOp then
    let .ref t := ty | throw "expected a borrowed key"
    return (kind,t)
  return (kind,ty)

/-- Keys collected in reverse order up to the first operand failure.
    Earlier dependencies take priority when reporting diagnostics. -/
structure Roots where
  keys : List Key
  error? : Option String := none

abbrev Operand := Keys.Kind × Nat

def collect (proc : CheckedProc) (bindings : List (String × Ty)) (sites : List Operand) (keys : List Key)
    (read : Check.Ordinals proc.decl := .direct proc.decl) : Roots :=
  match sites with
  | [] => { keys }
  | (kind,slot) :: rest =>
    match argument proc bindings kind slot read with
    | .error err => { keys, error? := some err }
    | .ok key =>
      collect proc bindings rest (if key == (.compare,.word) then keys else key::keys) read

/-- Reflexive relations need a simple branch or constant, but still require lowering. -/
@[inline] def workerOperand? (ins : Instr) : Option Operand :=
  match ins with
  | .step (.equal a b) .. | .step (.compareKeys _ a b) .. | .step (.relateRefs _ _ a b) .. =>
    if a == b then none else keyOperand? ins
  | _ => keyOperand? ins

@[inline] def operands (proc : CheckedProc) : Result (List Operand) :=
  proc.filterMapReachable fun ins _ => workerOperand? ins

@[inline] def body (proc : CheckedProc) (args : List Ty) (keys : List Key) : Roots :=
  if proc.code.any (fun ins => (keyOperand? ins).isSome) then
    match operands proc with
    | .error err => { keys, error? := some err }
    | .ok sites =>
      let read : Check.Ordinals proc.decl :=
        if sites.tail.isEmpty then .direct proc.decl else .shared proc.decl
      collect proc (proc.decl.params.zip args) sites keys read
  else { keys }

/-- Share the source procedure index across all concrete key requests. -/
def gather (p : Checked) (all : List ProcInstance) (keys : List Key)
    (lookup : SourceLookup p := .indexed p) : Roots :=
  visit lookup.val all keys
where
  visit (find : String → Result CheckedProc) : List ProcInstance → List Key → Roots
    | [], keys => { keys }
    | i :: rest, keys =>
      match find i.name with
      | .error err => { keys, error? := some err }
      | .ok proc =>
        match body proc i.types keys with
        | ⟨more,none⟩ => visit find rest more
        | failed => failed

def finish (roots : Roots) (found : List Key) : Result (List Key) :=
  match roots.error? with
  | some err => .error err
  | none => .ok found

def resolve (records : List Record) (roots : Roots) : Result (List Key) := do
  if roots.keys.isEmpty then return ← finish roots []
  let (found,cyclic) ← Analysis.Postorder.ofRoots roots.keys.reverse (dependencies records)
  if cyclic then throw "cyclic structural key dependency"
  finish roots found

end Vive.Core.KeyLower.Requests

namespace Vive.Core.KeyLower

/-- Dependency order of the concrete structural key workers. -/
def requests (p : Checked) (all : List ProcInstance)
    (lookup : SourceLookup p := .indexed p) : Result (List (Keys.Kind × Ty)) :=
  Requests.resolve p.records (Requests.gather p all [] lookup)

end Vive.Core.KeyLower
