-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax
import Vive.Analysis.Associations
import Vive.Analysis.Tables
import Vive.Core.Syntax.Alternatives
import Vive.Core.StorageProvider
import Vive.Frontend.Header
import Vive.Frontend.Inputs

/-! Resolve one nominal declaration under its module’s type scope. -/
namespace Vive.Frontend
open Vive.Core
open Vive.SourceSlots (identifier)
open Header (Resolve slot)

structure RecordSource where
  location : String
  origin : String
  name : String
  params : List String
  fields : List String
  isPrivate : Bool
  isResource : Bool
  isHostOwned : Bool
  isHostView : Bool
  isVariant : Bool
  openCases : Bool
  mobile : Bool
  issuedIn : Option String
  disposerIssuer? : Option String
  emptyValue? : Option (List (String × Int)) := none

def RecordSource.header (origin : String) (ln : RecordHeader) : Result RecordSource := do
  let (isPrivate,mobile,words) := Vive.Source.recordModifiers ln.words
  let kind :: raw :: fields := words | throw "expected a record or resource declaration"
  let isResource := kind == "resource"
  let isHostOwned := kind == "opaque"
  let (name, params) ← declaredName raw
  if reservedTypeName name then throw s!"reserved type name '{name}'"
  if isHostOwned && (!params.isEmpty || !fields.isEmpty) then
    throw "an opaque host type is concrete and has no source fields"
  return ⟨ln.location, origin, name, params, fields, isPrivate, isResource, isHostOwned, kind == "host", kind == "variant", ln.words.head? == some "sealed", mobile, ln.issuedIn, ln.issuers[1]?.join, ln.emptyValue?⟩

namespace RecordSource

def methodFields (words : List String) := read words []
where
  read : List String → List (Bool × String) → List (Bool × String)
    | "edit" :: field :: rest, rev => read rest ((true,field) :: rev)
    | field :: rest, rev => read rest ((false,field) :: rev)
    | [], rev => rev.reverse

def methodSlot (resolve : Resolve) (location : String) (field : Bool × String) : Result (Ty × MethodMode) := do
  let s ← slot resolve [] location field.2
  if field.1 && !s.live then throw "an edited interface slot must be live"
  return (s.ty, if field.1 then .edit else s.methodMode)

def vtableMember (resolve : Resolve) (location : String) (words : List String) : Result (String × MethodSlots) := do
  let member :: args := words | throw "expected an interface member"
  let slots ← (methodFields args).mapM (methodSlot resolve location)
  return (← identifier member,slots)

def vtable (resolve : Resolve) (r : RecordSource) (methods : List String) : Result Record := do
  unless r.params.isEmpty && !r.isResource && !r.isVariant && !r.isHostView && !r.mobile do
    throw "an open interface descriptor is a concrete borrowed record"
  let items ← (Syntax.Variants.alternatives methods).mapM (vtableMember resolve r.location)
  return {name := r.name,origin := r.origin,isPrivate := r.isPrivate,fields := [],vtable := items}

structure Attributes where
  alignment : Option Nat
  anchor : Option Ty
  anchorField : Option String
  pairedFields : Option (String × String)
  derives : List ValueUse

def readAlignment (text : String) : Result Nat := do
  let some n := text.toNat? | throw "expected a power-of-two alignment"
  unless n > 0 && (n &&& (n-1)) == 0 do throw "expected a power-of-two alignment"
  return n

def derivedUse : String → Result ValueUse
  | "copy" => pure .duplicate
  | "forget" => pure .forget
  | "share" => pure .share
  | n => throw s!"unknown derived use '{n}'"

def readDerives (suffix : List String) : Result (List ValueUse) := do
  let ops ← (suffix.drop 1).mapM derivedUse
  if !suffix.isEmpty && (ops.isEmpty || !decide ops.Nodup) then
    throw "expected distinct operations after derive"
  return ops

def attributes (resolve : Resolve) (r : RecordSource) (members : Vive.Source.RecordMembers) : Result Attributes := do
  if (r.isHostView || r.isHostOwned || r.isVariant) && (members.reprC || members.alignment.isSome || members.allocator.isSome || members.disposer.isSome) then
    throw "layout declarations apply to ordinary records"
  if members.peer.isSome && (r.issuedIn != some r.origin || !r.isPrivate || r.isResource || r.isVariant || r.isHostView ||
      r.isHostOwned || members.allocator.isSome || members.disposer.isSome) then
    throw "only the declaring source of an ordinary private record can name a layout peer"
  let alignment ← members.alignment.mapM readAlignment
  let anchor ← members.anchor.mapM (resolve r.params)
  let anchorField ← members.viaField.mapM identifier
  let pairedFields ← members.paired.mapM fun (a,b) => do pure (← identifier a, ← identifier b)
  let derives ← readDerives members.derives
  return ⟨alignment,anchor,anchorField,pairedFields,derives⟩

def common (r : RecordSource) (a : Attributes) (fields : List Field) : Record :=
  {name := r.name,params := r.params,fields,origin := r.origin,isPrivate := r.isPrivate,
   mobile := r.mobile,anchor := a.anchor,anchorField := a.anchorField,pairedFields := a.pairedFields,derives := a.derives,
   emptyValue? := r.emptyValue?}

def readField (resolve : Resolve) (r : RecordSource) (token : String) : Result Slot := do
  let s ← slot resolve r.params r.location token
  if s.origins.isSome then throw "only borrowed results can declare a borrow source"
  unless s.live do throw s!"record field '{s.name}' cannot be vacant"
  return s

abbrev isMarker := Vive.Source.RecordMembers.isMarker

def readFields (resolve : Resolve) (r : RecordSource) (tokens : List String) : Result (List Field × List String) := do
  let (fields,readable) ← gather tokens [] #[] #[]
  Identifier.distinct "record field" (fields.map (·.name))
  return (fields,readable)
where
  gather : List String → List String → Array Field → Array String → Result (List Field × List String)
    | [], [], fields, readable => pure (fields.toList,readable.toList)
    | [], mark :: _, _, _ => throw s!"'{mark}' must precede a field"
    | token :: rest, markers, fields, readable =>
      if isMarker token then
        if markers.contains token then throw s!"'{token}' must precede a field"
        else gather rest (token :: markers) fields readable
      else do
        let s ← readField resolve r token
        let fields := fields.push {s.toField with isOrderField := markers.contains "order"}
        let readable := if markers.contains "read" then readable.push s.name else readable
        gather rest [] fields readable

def product (r : RecordSource) (m : Vive.Source.RecordMembers) (a : Attributes)
    (fields : List Field) (readable : List String) : Record :=
  let privateDisposer? := do
    let file ← r.disposerIssuer?
    return (file,← m.disposer.bind StorageProvider.worker?)
  let disposer := privateDisposer?.elim m.disposer fun (file,_) => m.disposer.map (· ++ "@" ++ file)
  {r.common a fields with
    isResource := r.isResource, isHostOwned := r.isHostOwned, isHostView := r.isHostView,
    disposer, privateDisposer?,
    allocator := m.allocator.map (fun (allocate,release) => {allocate,release}),
    alignment := a.alignment, reprC := m.reprC, readableFields := readable,
    issuedIn := r.issuedIn, peer := m.peer.map (Vive.Source.peerPath r.origin)}

abbrev Arm := String × List Slot

def readArm (resolve : Resolve) (r : RecordSource) (tags : Std.HashSet String) (words : List String) : Result Arm := do
  let arm :: payload := words | throw "expected a named alternative"
  let arm ← identifier arm
  if tags.contains arm then throw s!"duplicate case '{arm}'"
  let slots ← payload.mapM (slot resolve r.params r.location)
  Identifier.distinct "payload field" (slots.map (·.name))
  unless slots.all (fun f => f.live && f.origins.isNone) do throw "a variant payload must be initialized"
  return (arm,slots)

def readArms (resolve : Resolve) (r : RecordSource) (tokens : List String) : Result (List Arm) :=
  gather (Syntax.Variants.declaredArms tokens) {} []
where
  gather : List (List String) → Std.HashSet String → List Arm → Result (List Arm)
    | [], _, rev => pure rev.reverse
    | words :: rest, tags, rev => do
      let arm ← readArm resolve r tags words
      gather rest (tags.insert arm.1) (arm::rev)

def Arm.fields (arm : Arm) :=
  arm.2.map fun f => {f.toField with name := arm.1 ++ "." ++ f.name}

def variant (r : RecordSource) (a : Attributes) (arms : List Arm) : Record :=
  -- Region recovery uses the same field names as the physical payload.
  let emptyValue? := do
    let fields ← r.emptyValue?
    let (tag,_) ← arms.head?
    return fields.map fun (k,n) => (tag ++ "." ++ k,n)
  {r.common a (arms.flatMap Arm.fields) with
    emptyValue?, cases := arms.map fun arm => (arm.1,arm.2.length), openCases := r.openCases}

def declaration (resolve : Resolve) (r : RecordSource) : Result Record :=
  match r.fields with
  | "vtable" :: methods => vtable resolve r methods
  | _ => do
    let members := Vive.Source.recordMembers r.fields
    let attrs ← attributes resolve r members
    if r.isVariant then
      return variant r attrs (← readArms resolve r members.fields)
    let (fields,readable) ← readFields resolve r members.productFields
    return product r members attrs fields readable

/-- Build this index only if a declaration selects fields. The membership
    evidence is erased from the native lookup. -/
abbrev ProductIndex (records : List Record) :=
  Std.DHashMap String (fun key => {r : Record // r ∈ records ∧ r.name = key})

def indexProducts (records : List Record) : ProductIndex records :=
  records.attach.foldl (fun index r => index.insert r.val.name ⟨r.val,r.property,rfl⟩) {}

def selectedProduct (products : ProductIndex records) (parent : Std.HashMap String Field)
    (child : String) : Result Record := do
  let some field := parent[child]? | throw s!"unknown field '{child}'"
  let .named ty _ := field.ty | throw s!"'{child}' must be a product to select a field"
  let some value := products.get? ty | throw s!"unknown record '{ty}'"
  unless value.val.cases.isEmpty do throw s!"'{child}' must be a product to select a field"
  return value.val

/-- Collect the first stored field with each requested name. Parents and
    children can both have wide layouts with a small visible selection. -/
@[noinline] def selectedFields (names : List String) (fields : List Field) :=
  collect (.ofList names) {} fields
where
  collect (pending : Std.HashSet String) (found : Std.HashMap String Field) :
      List Field → Std.HashMap String Field
    | [] => found
    | field :: rest =>
      if pending.isEmpty then found
      else if pending.contains field.name then
        collect (pending.erase field.name) (found.insert field.name field) rest
      else collect pending found rest

/-- Several children may share a product. Scan it once and report any
    missing name or invalid child in the original selection order. -/
def childFields (products : ProductIndex records) (selected : List (String × Result Record)) :=
  let valid := selected.filterMap fun (key,child) => child.toOption.map fun row => (row.name,key)
  let groups := Analysis.groupRows valid id
  Analysis.Associations.indexBy Prod.fst (fun (ty,keys) =>
    let fs := (products.get? ty).elim [] (·.val.fields)
    selectedFields keys fs) groups.toList

def wildcardNames (site : LayoutSite) (row : Record) : List String :=
  let names := row.fields.map (·.name)
  if row.canOpenAt site || (!row.isHostOwned && row.readableFields == names) then names else
    let granted := Std.HashSet.ofList row.readableFields
    names.filter fun key => !row.isHostOwned && granted.contains key

/-- Check declarations together so a selection can refer to a later product
    or a product named through a type alias. No selection reaches Core. -/
def checkSelectors (r : RecordSource) (parent : Record) (products : ProductIndex records) : Result Unit := do
  let keys := (Vive.Source.recordMembers r.fields).selectors
  let (all,named) := keys.partition (·.1 == "*")
  let fields := selectedFields (keys.map Prod.snd) parent.fields
  let wildcard ← all.mapM fun (_,child) => selectedProduct products fields child
  let children := wildcard.flatMap (wildcardNames parent.layoutSite)
  Identifier.distinct "record field" (parent.fields.map (·.name) ++ named.map (·.1) ++ children)
  let selected := named.map fun (name,child) => (name,selectedProduct products fields child)
  let members := childFields products selected
  for (name,row) in selected do
    let value ← row
    unless members[value.name]?.any (·.contains name) do throw s!"'{value.name}' has no field '{name}'"

end RecordSource
end Vive.Frontend
