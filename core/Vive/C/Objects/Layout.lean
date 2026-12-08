-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Syntax
import Vive.C.Objects.Actions
import Vive.C.Objects.Labels

namespace Vive.C.Objects
open Scalar (Place Expr)

/-- The C declaration environment supplies the named element type,
    its size and alignment, and member layout. Type facts are a
    target ABI contract at this boundary. -/
structure Layout where
  name : String
  size : Nat
  alignment : Nat
  body : Body
  labels : Labels

abbrev Scope := List (String × Nat)

def Scope.find (scope : Scope) (name : String) : Option (Nat × Nat) := do
  let i ← scope.findIdx? (·.1 == name)
  return (i,(← scope[i]?).2)

def displacement (scope : Scope) (terms : List Delta) : Option Position :=
  terms.foldlM (fun p term => do
    match term with
    | .offset n => return .member p n
    | .stride id n => return .item p (← scope.find id).1 n) .root

def Location.relative (l : Location) (g : Guard) (unit : String) (scope : Scope) : Option Position := do
  guard (l.toElement == g.toElement && l.unit == unit)
  displacement scope l.displacements

def ordinal (name : String) : Option Nat := do
  let i ← (name.drop 1).toNat?
  guard (name == "f" ++ toString i)
  return i

structure Member where
  position : Position
  body : Body
  labels : Labels

/-- Resolve C lvalues by their field names or the ordinal of a live
    induction variable. A subscript stays within its wrapper's array
    throughout the loop. -/
def resolve (root : Path) (shape : Body) (labels : Labels) (scope : Scope) (p : Path) : Option Member := do
  if p == root then return ⟨.root,shape,labels⟩
  match p with
  | .member b name =>
    let ⟨where_,.fields xs,member⟩ ← resolve root shape labels scope b | none
    let i ← if member.names.isEmpty then ordinal name else member.names.findIdx? (·.val == name)
    let (part,off) ← xs[i]?
    return ⟨.member where_ off,part,member.child i⟩
  | .index b id =>
    let ⟨where_,.loop n stride child,member⟩ ← resolve root shape labels scope b | none
    let (level,bound) ← scope.find id
    guard (bound ≤ n)
    return ⟨.item where_ level stride,child,member.element⟩
  | _ => none

def Layout.width (l : Layout) (member : Member) : Option Nat := do
  if member.position == .root then return l.size
  match member.body with
  | .scalar atom => return atom.width
  | .loop n stride _ => return n * stride
  | .fields _ => none

inductive Storage where
  | flag
  | integer (rep : Core.IntRep)
  deriving Repr, DecidableEq

def Storage.width : Storage → Nat
  | .flag => 1
  | .integer r => r.bits / 8

def Storage.named (name : String) : Option Storage := do
  if name == "bool" then return .flag
  let .fixed rep ← Scalar.CType.parse? name | none
  return .integer rep

def Storage.ofAtom (a : Atom) : Option Storage := do
  if a.ty matches .boolean then return .flag
  return .integer (← a.ty.intDomain?).rep

def Storage.test (ty : Storage) (op : Comparison) : Option Check := do
  match ty,op with
  | .flag,.flag => return ⟨1,.flag⟩
  | .integer rep,.minimum low => return ⟨ty.width,.minimum rep low⟩
  | .integer rep,.maximum high => return ⟨ty.width,.maximum rep high⟩
  | _,_ => none

def value : Path := .variable "value"

/-- Check the transfer direction and both addresses. Matching the
    symbolic offsets means the copy uses the same relative byte on
    either side for every iteration. -/
def Move.compile (l : Layout) (load : Bool) (unit : String) (g : Guard) (root : Path)
    (scope : Scope) (m : Move) : Option Copies := do
  guard (m.load == load && m.sizeOf_ == m.member)
  let field ← resolve root l.body l.labels scope m.member
  let address ← m.location.relative g unit scope
  guard (address == field.position)
  return .step address (← l.width field) .done

def Predicate.compile (l : Layout) (scope : Scope) (p : Predicate) : Option Checks := do
  let ⟨pos,.scalar a,_⟩ ← resolve value l.body l.labels scope p.path | none
  let storage ← Storage.ofAtom a
  guard (a.width == storage.width)
  return .step pos (← storage.test p.comparison) .done

/-- Inspections copy one scalar into a typed temporary. Every member
    comparison in the block reads those same copied bytes. -/
def Inspection.compile (l : Layout) (g : Guard) (scope : Scope) (i : Inspection) : Option Checks := do
  let storage ← Storage.named i.type_
  let m := i.move
  guard (m.load && m.member == value && m.sizeOf_ == value && !i.checks.isEmpty)
  let pos ← m.location.relative g l.name scope
  let tests ← i.checks.mapM fun p => do
    guard (p.path == value)
    storage.test p.comparison
  return .at_ pos tests

end Vive.C.Objects
