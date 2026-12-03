-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax
import Vive.Core.Syntax.Variants
import Vive.Frontend.Header

/-! Resolve one nominal declaration under its module’s type scope. -/
namespace Vive.Frontend
open Vive.Core
open Vive.SourceSlots (identifier)
open Header (Resolve slot distinct)

def RecordSource.typeName (name : String) : Result String := do
  let name ← identifier name
  if reservedTypeName name then throw s!"reserved type name '{name}'"
  return name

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

def RecordSource.header (origin : String) (ln : Line) : Result RecordSource := do
  let (isPrivate,mobile,words) := Vive.Source.recordModifiers ln.words
  let kind :: raw :: fields := words | throw "expected a record or resource declaration"
  let isResource := kind == "resource"
  let isHostOwned := kind == "opaque"
  let (name, params) ← declaredName raw
  let _ ← typeName name
  if isHostOwned && (!params.isEmpty || !fields.isEmpty) then
    throw "an opaque host type is concrete and has no source fields"
  return ⟨ln.location, origin, name, params, fields, isPrivate, isResource, isHostOwned, kind == "host", kind == "variant", ln.words.head? == some "sealed", mobile⟩

def RecordSource.declaration (resolve : Resolve) (r : RecordSource) : Result Record := do
  if let "vtable" :: methods := r.fields then
    unless r.params.isEmpty && !r.isResource && !r.isVariant && !r.isHostView && !r.mobile do
      throw "an open interface descriptor is a concrete borrowed record"
    let vtable ← (Syntax.Variants.alternatives methods).mapM fun words => do
      let member :: args := words | throw "expected an interface member"
      let slots ← args.mapM (slot resolve [] r.location)
      return (← identifier member,slots.map fun s => (s.ty,s.live))
    return {name := r.name,origin := r.origin,isPrivate := r.isPrivate,fields := [],vtable}
  let members := Vive.Source.recordMembers r.fields
  if (r.isHostView || r.isHostOwned || r.isVariant) && (members.reprC || members.alignment.isSome || members.allocator.isSome) then
    throw "layout declarations apply to ordinary records"
  let alignment ← members.alignment.mapM fun text => do
    let some n := text.toNat? | throw "expected a power-of-two alignment"
    unless n > 0 && (n &&& (n-1)) == 0 do throw "expected a power-of-two alignment"
    pure n
  let anchor ← members.anchor.mapM (resolve r.params)
  let anchorField ← members.viaField.mapM identifier
  let pairedFields ← members.paired.mapM fun (a,b) => do pure (← identifier a, ← identifier b)
  let tokens := members.fields
  let suffix := members.derives
  let derives ← suffix.drop 1 |>.mapM fun
    | "copy" => pure ValueUse.duplicate
    | "forget" => pure ValueUse.forget
    | "share" => pure ValueUse.share
    | n => throw s!"unknown derived use '{n}'"
  if !suffix.isEmpty && (derives.isEmpty || derives.eraseDups.length != derives.length) then
    throw "expected distinct operations after derive"
  if r.isVariant then
    let mut cases := #[]
    let mut members := #[]
    let mut tags : Std.HashSet String := {}
    let tokens := if tokens.head? == some "=" then tokens.drop 1 else tokens
    for words in Syntax.Variants.alternatives tokens do
      let arm :: payload := words | throw "expected a named alternative"
      let arm ← identifier arm
      if tags.contains arm then throw s!"duplicate case '{arm}'"
      tags := tags.insert arm
      let fs ← payload.mapM (slot resolve r.params r.location)
      distinct "payload field" (fs.map (·.name))
      unless fs.all (fun f => f.live && f.origins.isNone) do throw "a variant payload must be initialized"
      for f in fs do members := members.push {f.toField with name := arm ++ "." ++ f.name}
      cases := cases.push (arm,fs.length)
    return {
      name := r.name, params := r.params, fields := members.toList, cases := cases.toList, derives := derives, openCases := r.openCases
      origin := r.origin, isPrivate := r.isPrivate, anchor, anchorField, pairedFields }
  let mut fields := #[]
  let mut readable := #[]
  let mut markers : List String := []
  for token in tokens do
    if token == "read" || token == "order" then
      if markers.contains token then throw s!"'{token}' must precede a field"
      markers := token :: markers
    else
      let s ← slot resolve r.params r.location token
      if s.origins.isSome then throw "only borrowed results can declare a borrow source"
      unless s.live do throw s!"record field '{s.name}' cannot be vacant"
      fields := fields.push { s.toField with isOrderField := markers.contains "order" }
      if markers.contains "read" then readable := readable.push s.name
      markers := []
  if let mark :: _ := markers then throw s!"'{mark}' must precede a field"
  distinct "record field" (fields.toList.map (·.name))
  return { name := r.name, params := r.params, fields := fields.toList, origin := r.origin,
           isPrivate := r.isPrivate, isResource := r.isResource, isHostOwned := r.isHostOwned, isHostView := r.isHostView,
           allocator := members.allocator.map (fun (allocate,release) => {allocate,release})
           alignment, reprC := members.reprC, readableFields := readable.toList, anchor, anchorField, pairedFields, derives, mobile := r.mobile }

end Vive.Frontend
