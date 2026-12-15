-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Projection
import Vive.Core.Native.MappedC.Public
import Vive.Core.Native.MappedC.Owners.Contents

/-! Physical selectors derived from the application's member clauses
and the ordinal field types of the selected Core record schema. -/
namespace Vive.Core.Native.MappedC

open Vive.C.Mapped.Body (Element Projection WordShape)
open Vive.HostView.C (Binding)

inductive Logical where
  | lowWord
  | excluded (tag : Nat)
  | product (ty : Ty)
  | word
  | flag
  | host (kind : Vive.HostView.Kind)
  | vector
  | fullOwner
  | owner (contents : Owners.Contents)
  deriving Repr, DecidableEq, Inhabited

def Logical.forgettable : Logical → Bool
  | .vector | .fullOwner | .owner _ => false
  | _ => true

def logical : Ty → Option Logical
  | .buf .word => some .vector
  | .owner => some .fullOwner
  | ty@(.named ..) => some (.product ty)
  | .integer t => if t.storage.rep = IntDomain.word.rep then some .word else none
  | .word => some .word
  | .boolean => some .flag
  | .host k => some (.host k)
  | _ => none

structure Schema where
  records : List Record
  binding : Binding

def Schema.shape (s : Schema) (ty : Ty) : Option WordShape := do
  let .named name args := ty | none
  let decl ← s.records.find? (·.name == name)
  let fields := if args.isEmpty then decl.fields else decl.fieldsAt args
  guard (decl.params.length == args.length && fields.all (fun f => logical f.ty == some .word))
  if decl.cases.isEmpty then return .fields fields.length
  let widths := decl.cases.map Prod.snd
  guard (widths.length ≤ 256 && widths.sum == fields.length)
  return .arms widths

def Schema.physical (s : Schema) (ty : Ty) := (s.shape ty).map fun
  | .fields k => WordShape.fields k
  | .arms widths => .arms (widths.filter (· != 0))

def Schema.tags (s : Schema) (ty : Ty) :=
  match s.shape ty with
  | some (.arms widths) => widths.length
  | _ => 0

def Schema.arity (s : Schema) (ty : Ty) : Option Nat := do
  let .fields k ← s.shape ty | none
  return k

/-- Empty alternatives write only the tag. Otherwise fN starts after
the payloads of all earlier alternatives, including omitted empty ones. -/
def Schema.arm? (s : Schema) (ty : Ty) (tag : Nat) : Option (Nat × Nat) := do
  let .arms widths ← s.shape ty | none
  let width ← widths[tag]?
  return (if width == 0 then 0 else (widths.take tag).sum,width)

def Schema.element (s : Schema) : Vive.HostView.Element → Option Element
  | .text => some .text
  | .record n => (s.binding.typeName? n).map Element.record

def selector (f : Vive.HostView.C.Field) (ty : Logical) : Option Projection :=
  let p := path f.path
  match ty,f.access with
  | .word,.value => some (.word p)
  | .flag,.value => some (.flag p)
  | .host (.record _),.value => some (.pointer p)
  | .host (.record _),.address => some (.address p)
  | .host .text,.count n => some (.span true p (.counted (path n)))
  | .host (.slice _),.count n => some (.span false p (.counted (path n)))
  | .host .text,.array => some (.span true p .array)
  | .host (.slice _),.array => some (.span false p .array)
  | .host .text,.value => some (.descriptor true p)
  | .host (.slice _),.value => some (.descriptor false p)
  | _,_ => none

structure Member where
  name : String
  ty : Logical
  select : Projection
  deriving Repr, DecidableEq

def Schema.field (s : Schema) (recName : String) (i : Nat) : Option Member := do
  let rec_ ← s.records.find? (·.name == recName)
  let field ← rec_.fields[i]?
  let ty ← logical field.ty
  let mapping ← s.binding.field? recName field.name
  return ⟨field.name,ty,← selector mapping ty⟩

end Vive.Core.Native.MappedC
