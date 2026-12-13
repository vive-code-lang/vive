-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.HostView.Schema
import Vive.Identifier

namespace Vive.HostView
open Core

def Rust.rootName (name : String) := ["crate", "self", "super"].contains name

/-- Rust keywords apart from Self are lowercase words. Path roots keep their syntax. -/
def Rust.rawName (name : String) :=
  if name.all Char.isLower && !rootName name then "r#" ++ name else name

/-- The enum layout and constructor used by both sides of a Rust binding. -/
structure RustVariant where
  rep : IntRep
  type : String
  name : String
  deriving BEq

private def RustVariant.parse (width name : String) : Except String RustVariant := do
  let some rep@⟨false,_⟩ := IntRep.ofName? width | throw s!"expected an unsigned tag width: {width}"
  let parts := name.splitOn "::"
  unless parts.length ≥ 2 && parts.all (Identifier.valid ·) do throw s!"expected Rust enum variant: {name}"
  let parts := parts.map Rust.rawName
  return ⟨rep,String.intercalate "::" parts.dropLast,parts.getLast!⟩

/-- A concrete binding may implement a Core field by borrowing a Rust struct member.
    Unlisted fields remain ordinary host methods. -/
structure Member where
  record : String
  field : String
  path : String
  variant : Option RustVariant := none
  deriving BEq

def Member.parse (text : String) : Except String (List Member) := do
  let mut result := []
  for line in text.splitOn "\n" do
    let parts := ((line.splitOn "#").head!.split Char.isWhitespace) |>.filter (!·.isEmpty)
    if parts.isEmpty then continue
    let (qualified, path, variant) ← match parts with
      | [name, path] => pure (name, path, none)
      | [name, path, "is", width, variant] => pure (name, path, some (width, variant))
      | _ => throw s!"expected Record.field member.path [is u8|u16|u32|u64 Type::Variant]: {line}"
    let some (record, field) := projectedField? qualified | throw s!"expected Record.field: {qualified}"
    let fields := path.splitOn "."
    unless fields.all (Identifier.valid ·) do throw s!"invalid Rust member path: {path}"
    let path := String.intercalate "." (fields.map Rust.rawName)
    let variant ← variant.mapM fun (width,v) => RustVariant.parse width v
    result := ⟨record, field, path, variant⟩ :: result
  return result.reverse

def Member.validate (members : List Member) (schema : List Record) (label : String → String) : Except String Unit := do
  if members.isEmpty then return ()
  let catalog := Analysis.Associations.ofList (schema.map fun r =>
    (r.name,r.isHostView,Thunk.mk fun _ => Analysis.Associations.ofList (r.fields.map fun f => (f.name,f))))
  let mut seen : Std.HashSet (String × String) := {}
  for m in members do
    let name := label m.record
    if seen.contains (m.record,m.field) then throw s!"duplicate Rust member: {name}.{m.field}"
    seen := seen.insert (m.record,m.field)
    let some (view,fields) := catalog.lookup m.record | throw s!"unknown projected host record: {name}"
    unless view do throw s!"expected a borrowed host record: {name}"
    let some f := fields.get.lookup m.field | throw s!"unknown projected host field: {name}.{m.field}"
    if m.variant.isSome && f.ty != .boolean then throw "a Rust variant test requires a bool host field"
    match f.ty with
    | .word | .boolean | .host _ => pure ()
    | _ => throw s!"use a host method for {name}.{m.field}: {f.ty.spelling}"

/-- The declaration-order layout is a specialization candidate. Rust checks every
    observed offset and the array stride against its concrete type at compile time. -/
structure MemberColumn where
  key : String
  source : Member
  cType : String
  rustType : String

structure MemberShape where
  record : String
  tag : String
  columns : List MemberColumn

def Member.column? (source : Member) (key : String) (ty : Ty) : Option MemberColumn := do
  let (c, rust) ← match ty, source.variant with
    | .word, _ => some ("uint64_t", "u64")
    | .boolean, none => some ("bool", "bool")
    | .boolean, some tag => some (tag.rep.ctype, tag.rep.spelling)
    | .host .text, _ => some ("vv_rust_string_storage", "self::alloc::string::String")
    | .host (.slice .text), _ => some ("vv_rust_strings_storage", "self::alloc::vec::Vec<self::alloc::string::String>")
    | _, _ => none
  return {key, source, cType := c, rustType := rust}

end Vive.HostView
