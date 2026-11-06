-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.HostView.Schema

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

def protocol (schema : List Record) (comparesText := false) : String :=
  let records := schema.flatMap fun r =>
    s!"type {rustName r.name};" :: r.fields.map fun f =>
      let output := match f.ty with | .host h => (ty h).replace "H::" "Self::" | .boolean => "bool" | _ => "u64"
      s!"fn {accessor schema r.name f.name}<'call>(x: &'call Self::{rustName r.name}) -> {output};"
  String.intercalate "\n" (["pub trait Host {"] ++ (if comparesText then ["const INLINE_TEXT: bool = false;"] else []) ++
    records ++ ["}"])

def bounds (schema : List Record) : String :=
  if schema.isEmpty then "" else " where " ++ String.intercalate ", " (schema.map fun r => s!"H::{rustName r.name}: 'call")

end Vive.HostView.Rust
