-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.HostView.Member

namespace Vive.HostView.Rust

open Core

private def encodedName (name : String) : String :=
  String.intercalate "_" (name.toList.map fun c => toString c.toNat)
private def rustName (name : String) : String :=
  let reserved := ["_", "as", "async", "await", "become", "box", "break", "const", "continue",
    "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if",
    "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv",
    "pub", "ref", "return", "safe", "self", "Self", "static", "struct", "super", "trait", "true",
    "try", "type", "typeof", "union", "unsafe", "unsized", "use", "virtual", "where", "while", "yield"]
  if name == "INLINE_TEXT" || name.startsWith "ViveEsc_" || reserved.contains name ||
      !name.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_')) then
    "ViveEsc_" ++ encodedName name
  else name
def associated := rustName

def accessor (schema : List Record) (record member : String) : String :=
  let preferred := fun r m => rustName (r.toLower ++ "_" ++ m)
  let candidate := preferred record member
  let count := schema.foldl (fun n r => n + (r.fields.filter fun f => preferred r.name f.name == candidate).length) 0
  if count == 1 then candidate else "ViveEsc_" ++ encodedName record ++ "__" ++ encodedName member

def ty : Kind → String
  | .text => "&'call str"
  | .record n => s!"&'call H::{rustName n}"
  | .slice (.record n) => s!"&'call [H::{rustName n}]" | .slice .text => "&'call [String]"

def protocol (schema : List Record) (comparesText := false) (members : List Member := []) : String :=
  let records := schema.flatMap fun r =>
    s!"type {rustName r.name};" :: r.fields.filterMap fun f =>
      if (Member.find? members r.name f.name).isSome then none else
      let output := match f.ty with | .host h => (ty h).replace "H::" "Self::" | .boolean => "bool" | _ => "u64"
      some s!"fn {accessor schema r.name f.name}<'call>(x: &'call Self::{rustName r.name}) -> {output};"
  String.intercalate "\n" (["pub trait Host {"] ++ (if comparesText then ["const INLINE_TEXT: bool = false;"] else []) ++
    records ++ ["}"])

def bounds (schema : List Record) : String :=
  if schema.isEmpty then "" else " where " ++ String.intercalate ", " (schema.map fun r => s!"H::{rustName r.name}: 'call")

def rawType : Ty → String
  | .host (.record _) => "*const u8"
  | .host _ => "RawSlice"
  | .boolean => "bool"
  | _ => "u64"

def encode (value : String) : Ty → String
  | .host (.record _) => value ++ " as *const _ as *const u8"
  | .host _ => "RawSlice { data: " ++ value ++ ".as_ptr().cast(), len: " ++ value ++ ".len() }"
  | _ => value

def tagType (key : String) := "ViveTag_" ++ key

/-- The Rust accessor checks the exact stored type and lends the original member. -/
def memberGetter (symbol key record : String) (ty : Ty) (member : Member) : List String := Id.run do
  let attr := fun suffix => "#[unsafe(export_name = \"" ++ symbol ++ "_" ++ key ++ suffix ++ "\")]"
  let recordTy := "<BoundHost as Host>::" ++ associated record
  let (storage, read) := match ty with
    | .host .text => ("self::alloc::string::String", "field.as_str()")
    | .host (.slice .text) => ("self::alloc::vec::Vec<self::alloc::string::String>", "field.as_slice()")
    | .host (.slice (.record n)) => ("self::alloc::vec::Vec<<BoundHost as Host>::" ++ associated n ++ ">", "field.as_slice()")
    | .host (.record n) => ("<BoundHost as Host>::" ++ associated n, "field")
    | .boolean => match member.variant with
      | some (_, v) => (tagType key, "matches!(field, " ++ tagType key ++ "::" ++ (v.splitOn "::").getLast! ++ ")")
      | none => ("bool", "*field")
    | _ => ("u64", "*field")
  let mut lines := [attr "_offset", "static OFFSET_" ++ key.toUpper ++ ": usize = core::mem::offset_of!(" ++ recordTy ++ ", " ++ member.path ++ ");"]
  if let some (width, v) := member.variant then
    let tag := tagType key ++ "::" ++ (v.splitOn "::").getLast!
    lines := lines ++ ["const _: " ++ width ++ " = " ++ tag ++ " as " ++ width ++ ";", attr "_tag",
      "static TAG_" ++ key.toUpper ++ ": " ++ width ++ " = unsafe { core::mem::transmute::<" ++ tagType key ++ ", " ++ width ++ ">(" ++ tag ++ ") };"]
  return lines ++ ["#[inline]", "fn member_" ++ key ++ "(record: &" ++ recordTy ++ ") -> " ++ rawType ty ++ " {",
    "    let member = &raw const record." ++ member.path ++ ";",
    "    let _: *const " ++ storage ++ " = member;",
    "    let field = &record." ++ member.path ++ ";", "    let value = " ++ read ++ ";",
    "    " ++ encode "value" ty, "}", attr "", "unsafe extern \"C-unwind\" fn bound_" ++ key ++ "(p: *const u8) -> " ++ rawType ty ++ " {",
    "    member_" ++ key ++ "(unsafe { &*p.cast::<" ++ recordTy ++ ">() })", "}"]

end Vive.HostView.Rust
