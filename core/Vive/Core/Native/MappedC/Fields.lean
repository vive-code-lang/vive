-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Projection
import Vive.Core.Native.MappedC.Public
import Vive.Core.Native.MappedC.Owners.Contents

/-! Physical selectors derived from the application's member clauses
and the ordinal field types of the selected Core record schema. -/
namespace Vive.Core.Native.MappedC

open Vive.C.Mapped.Body (Element Projection)
open Vive.HostView.C (Binding)

inductive Logical where
  | lowWord
  | product (name : String)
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
  | .named name [] => some (.product name)
  | .word => some .word
  | .boolean => some .flag
  | .host k => some (.host k)
  | _ => none

structure Schema where
  records : List Record
  binding : Binding

def Schema.arity (s : Schema) (name : String) : Option Nat := do
  let decl ← s.records.find? (·.name == name)
  guard (decl.cases.isEmpty && decl.fields.all (fun f => f.ty == .word))
  return decl.fields.length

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
