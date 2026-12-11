-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Projection
import Vive.Identifier

namespace Vive.HostView
open Core

/-- A concrete binding may implement a Core field by borrowing a Rust struct member.
    Unlisted fields remain ordinary host methods. -/
structure Member where
  record : String
  field : String
  path : String
  variant : Option (String × String) := none
  deriving BEq

def Member.find? (members : List Member) (record field : String) : Option Member :=
  members.find? fun m => m.record == record && m.field == field

def Member.parse (text : String) : Except String (List Member) := do
  let mut result := []
  for line in text.splitOn "\n" do
    let parts := ((line.splitOn "#").head!.split Char.isWhitespace) |>.filter (!·.isEmpty)
    if parts.isEmpty then continue
    let (qualified, path, variant) ← match parts with
      | [name, path] => pure (name, path, none)
      | [name, path, "is", width, variant] => pure (name, path, some (width, variant))
      | _ => throw s!"expected Record.field member.path [is u8|u16|u32|u64 Type::Variant]: {line}"
    let [record, field] := qualified.splitOn "." | throw s!"expected Record.field: {qualified}"
    unless (path.splitOn ".").all (fun s => Identifier.valid s) do throw s!"invalid Rust member path: {path}"
    if let some (width, v) := variant then
      unless ["u8", "u16", "u32", "u64"].contains width do throw s!"expected an unsigned tag width: {width}"
      let components := v.splitOn "::"
      unless components.length >= 2 && components.all (fun s => Identifier.valid s) do throw s!"expected Rust enum variant: {v}"
    if (Member.find? result record field).isSome then throw s!"duplicate Rust member: {qualified}"
    result := result ++ [⟨record, field, path, variant⟩]
  return result

def Member.validate (members : List Member) (schema : List Record) : Except String Unit := do
  for m in members do
    let some r := schema.find? (·.name == m.record) | throw s!"unknown projected host record: {m.record}"
    unless r.isHostView do throw s!"expected a borrowed host record: {m.record}"
    let some f := r.fields.find? (·.name == m.field) | throw s!"unknown projected host field: {m.record}.{m.field}"
    if m.variant.isSome && f.ty != .boolean then throw "a Rust variant test requires a bool host field"
    match f.ty with
    | .word | .boolean | .host _ => pure ()
    | _ => throw s!"use a host method for {m.record}.{m.field}: {f.ty.spelling}"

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

def memberShapes (schema : List Record) (members : List Member) : List MemberShape :=
  schema.zipIdx.filterMap fun (record, i) => do
    guard (!record.fields.isEmpty)
    let columns ← record.fields.zipIdx.mapM fun (field, j) => do
      let source ← Member.find? members record.name field.name
      let (c, rust) ← match field.ty, source.variant with
        | .word, _ => some ("uint64_t", "u64")
        | .boolean, none => some ("bool", "bool")
        | .boolean, some (w, _) => some ("uint" ++ w.drop 1 ++ "_t", w)
        | .host .text, _ => some ("vv_rust_string_storage", "self::alloc::string::String")
        | .host (.slice .text), _ => some ("vv_rust_strings_storage", "self::alloc::vec::Vec<self::alloc::string::String>")
        | _, _ => none
      return {key := Projection.fieldKey i j, source, cType := c, rustType := rust : MemberColumn}
    return {record := record.name, tag := s!"Shape{i}", columns}

end Vive.HostView
