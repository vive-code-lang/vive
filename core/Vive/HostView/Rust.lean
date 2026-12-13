-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Member
import Vive.HostView.Projection

namespace Vive.HostView.Rust

open Core

private def encodedName (name : String) : String :=
  String.intercalate "_" (name.toList.map fun c => toString c.toNat)

private def reserved : Std.HashSet String := .ofList
  ["_", "as", "async", "await", "become", "box", "break", "const", "continue",
    "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if",
    "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv",
    "pub", "ref", "return", "safe", "self", "Self", "static", "struct", "super", "trait", "true",
    "try", "type", "typeof", "union", "unsafe", "unsized", "use", "virtual", "where", "while", "yield"]

private def rustName (name : String) : String :=
  if name == "INLINE_TEXT" || name.startsWith "ViveEsc_" || reserved.contains name ||
      !name.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_')) then
    "ViveEsc_" ++ encodedName name
  else name
def associated := rustName

def rawSlice (public_ : Bool) :=
  let k := if public_ then "pub " else ""
  "#[repr(C)]\n" ++ k ++ "struct RawSlice { " ++ k ++ "data: *const u8, " ++ k ++ "len: usize }"

def rawResult (name : Ty → String) (t : Ty) :=
  if let .ref e := t then "*const " ++ name e
  else if t.isLoan then "RawSlice"
  else name t

/-- The C callback key and Rust method name identify the same field.
    A concrete member can implement the method directly. -/
structure FieldAccess where
  key : String
  ty : Ty
  method : String
  member : Option Member

structure RecordAccess where
  name : String
  associated : String
  stride : String
  fields : List FieldAccess
  shape : Option MemberShape

structure Bindings where
  records : List RecordAccess
  /-- Resolved callback keys in the order of the requested Rust projections. -/
  members : List (String × Member)
  shapes : List MemberShape

private def memberShape? (record : String) (index : Nat) (fields : List FieldAccess) : Option MemberShape := do
  guard (!fields.isEmpty)
  let columns ← fields.mapM fun f => do (← f.member).column? f.key f.ty
  return { record, tag := s!"Shape{index}", columns }

private def methodPrefix (record : String) := record.toLower ++ "_"

def labelType (label : String → String) : Ty → Ty
  | .host (.record n) => .host (.record (label n))
  | .host (.slice (.record n)) => .host (.slice (.record (label n)))
  | t => t

/-- Reserve names across the whole reachable schema, including fields supplied
    by concrete members. Switching to a direct getter leaves the other names intact. -/
def bindings (schema : List Record) (requested : List Member) (label : String → String) : Bindings := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for r in schema do
    let stem := methodPrefix (label r.name)
    for f in r.fields do
      let key := stem ++ f.name
      counts := counts.insert key (counts.getD key 0 + 1)
  let byField := Analysis.Associations.ofList (requested.zipIdx.map fun (m,i) => ((m.record,m.field),(m,i)))
  let mut members := Array.replicate requested.length none
  let mut plans : Array RecordAccess := #[]
  for (r,i) in schema.zipIdx do
    let publicName := label r.name
    let stem := methodPrefix publicName
    let mut accessors : Array FieldAccess := #[]
    for (f,j) in r.fields.zipIdx do
      let name := stem ++ f.name
      let method := if counts[name]! == 1 then rustName name else
        "ViveEsc_" ++ encodedName publicName ++ "__" ++ encodedName f.name
      let key := Projection.fieldKey i j
      let selected := byField.lookup (r.name,f.name)
      if let some (member,k) := selected then members := members.set! k (some (key,member))
      accessors := accessors.push {key,ty := labelType label f.ty,method,member := selected.map Prod.fst}
    let fields := accessors.toList
    plans := plans.push {
      name := r.name, associated := associated publicName, stride := Projection.strideKey i,
      fields, shape := memberShape? publicName i fields }
  let records := plans.toList
  return {records,members := members.toList.filterMap id,shapes := records.filterMap (·.shape)}

def ty : Kind → String
  | .text => "&'call str"
  | .record n => s!"&'call H::{rustName n}"
  | .slice (.record n) => s!"&'call [H::{rustName n}]" | .slice .text => "&'call [String]"

def protocol (schema : List RecordAccess) (comparesText := false) : String :=
  let records := schema.flatMap fun r =>
    s!"type {r.associated};" :: r.fields.filterMap fun f =>
      if f.member.isSome then none else
      let output := match f.ty with | .host h => (ty h).replace "H::" "Self::" | .boolean => "bool" | _ => "u64"
      some s!"fn {f.method}<'call>(x: &'call Self::{r.associated}) -> {output};"
  String.intercalate "\n" (["pub trait Host {"] ++ (if comparesText then ["const INLINE_TEXT: bool = false;"] else []) ++
    records ++ ["}"])

def bounds (schema : List RecordAccess) : String :=
  if schema.isEmpty then "" else " where " ++ String.intercalate ", " (schema.map fun r => s!"H::{r.associated}: 'call")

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
def memberGetter (symbol key owner : String) (ty : Ty) (member : Member) : List String := Id.run do
  let attr := fun suffix => "#[unsafe(export_name = \"" ++ symbol ++ "_" ++ key ++ suffix ++ "\")]"
  let recordTy := "<BoundHost as Host>::" ++ owner
  let (storage, read) := match ty with
    | .host .text => ("self::alloc::string::String", "field.as_str()")
    | .host (.slice .text) => ("self::alloc::vec::Vec<self::alloc::string::String>", "field.as_slice()")
    | .host (.slice (.record n)) => ("self::alloc::vec::Vec<<BoundHost as Host>::" ++ associated n ++ ">", "field.as_slice()")
    | .host (.record n) => ("<BoundHost as Host>::" ++ associated n, "field")
    | .boolean => match member.variant with
      | some v => (tagType key, "matches!(field, " ++ tagType key ++ "::" ++ v.name ++ ")")
      | none => ("bool", "*field")
    | _ => ("u64", "*field")
  let mut lines := [attr "_offset", "static OFFSET_" ++ key.toUpper ++ ": usize = core::mem::offset_of!(" ++ recordTy ++ ", " ++ member.path ++ ");"]
  if let some v := member.variant then
    let width := v.rep.spelling
    let tag := tagType key ++ "::" ++ v.name
    lines := lines ++ ["const _: " ++ width ++ " = " ++ tag ++ " as " ++ width ++ ";", attr "_tag",
      "static TAG_" ++ key.toUpper ++ ": " ++ width ++ " = unsafe { core::mem::transmute::<" ++ tagType key ++ ", " ++ width ++ ">(" ++ tag ++ ") };"]
  return lines ++ ["#[inline]", "fn member_" ++ key ++ "(record: &" ++ recordTy ++ ") -> " ++ rawType ty ++ " {",
    "    let member = &raw const record." ++ member.path ++ ";",
    "    let _: *const " ++ storage ++ " = member;",
    "    let field = &record." ++ member.path ++ ";", "    let value = " ++ read ++ ";",
    "    " ++ encode "value" ty, "}", attr "", "unsafe extern \"C-unwind\" fn bound_" ++ key ++ "(p: *const u8) -> " ++ rawType ty ++ " {",
    "    member_" ++ key ++ "(unsafe { &*p.cast::<" ++ recordTy ++ ">() })", "}"]

end Vive.HostView.Rust
