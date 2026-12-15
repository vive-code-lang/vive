-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.C.Mapped.Worker.Projection
import Vive.Core.Native.MappedC.Public
import Vive.Core.Native.MappedC.Owners.Contents

/-! Physical selectors derived from the application's member clauses
and the ordinal field types of the selected Core record schema. -/
namespace Vive.Core.Native.MappedC

open Vive.C.Mapped.Body (Element Projection RecordShape)
open Vive.HostView.C (Binding)

inductive Logical where
  | lowWord
  | fixed (rep : IntRep)
  | octet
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
  | .excluded _ | .vector | .fullOwner | .owner _ => false
  | _ => true

def Logical.integer (d : IntDomain) : Logical :=
  if d == .octet then .octet else if d.rep == IntDomain.word.rep then .word else .fixed d.rep

def logical : Ty → Option Logical
  | .buf .word => some .vector
  | .owner => some .fullOwner
  | ty@(.named ..) => some (.product ty)
  | .integer t => some (.integer t.storage)
  | .octet => some .octet
  | .word => some .word
  | .boolean => some .flag
  | .host k => some (.host k)
  | _ => none

structure Schema where
  records : List Record
  binding : Binding

def Schema.shape (s : Schema) (ty : Ty) : Option (RecordShape Logical) := do
  let .named name args := ty | none
  let decl ← s.records.find? (·.name == name)
  guard (decl.params.length == args.length)
  let fields := if args.isEmpty then decl.fields else decl.fieldsAt args
  let types ← fields.mapM (logical ∘ (·.ty))
  let layout := if decl.cases.isEmpty then RecordShape.fields types else .arms (decl.cases.map Prod.snd) types
  guard (layout.members.all Logical.forgettable && layout.widths.all fun ws => ws.length ≤ 256 && ws.sum == types.length)
  return layout

/-- By-value children resolve to typedefs from the same unit. The
declaration count bounds the depth of a tree of complete C types. -/
def Schema.fits (s : Schema) (aliases : List (String × RecordShape String)) : Nat → Ty → RecordShape String → Bool
  | 0,_,_ => false
  | n+1,ty,c => (s.shape ty).any fun layout =>
    layout.widths.map (List.filter (· != 0)) == c.widths && layout.members.length == c.members.length &&
      Analysis.Zipped.all layout.members c.members fun t name => match t with
        | .word => name == "uint64_t"
        | .octet => name == "uint8_t"
        | .fixed r => name == r.ctype
        | .flag => name == "bool"
        | .product child => (aliases.lookup name).any (s.fits aliases n child)
        | _ => false

def Schema.tags (s : Schema) (ty : Ty) :=
  match s.shape ty with
  | some (.arms widths _) => widths.length
  | _ => 0

def Schema.members? (s : Schema) (ty : Ty) : Option (List Logical) := do
  let .fields xs ← s.shape ty | none
  return xs

def Schema.arm? (s : Schema) (ty : Ty) (tag : Nat) : Option (Nat × List Logical) := do
  let .arms widths xs ← s.shape ty | none
  let width ← widths[tag]?
  let first := if width == 0 then 0 else (widths.take tag).sum
  return (first,(xs.drop first).take width)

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
