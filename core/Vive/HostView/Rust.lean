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
def accessor (schema : List Record) (record member : String) : String :=
  let preferred := fun r m => rustName (r.toLower ++ "_" ++ m)
  let candidate := preferred record member
  let count := schema.foldl (fun n r => n + (r.fields.filter fun f => preferred r.name f.name == candidate).length) 0
  if count == 1 then candidate else "ViveEsc_" ++ encodedName record ++ "__" ++ encodedName member

def ty : Kind → String
  | .text => "&'call str"
  | .record n => s!"&'call H::{rustName n}"
  | .slice (.record n) => s!"&'call [H::{rustName n}]" | .slice .text => "&'call [String]"

/-- A host with bounded short text can opt into fixed-size, in-bounds loads.
    Both paths compare the full byte strings even if a longer value is supplied. -/
private def textSupport := r#"pub const INLINE_TEXT_BYTES: usize = 2 * std::mem::size_of::<u64>();
#[inline]
fn vive_text_equal<H: Host>(left: &str, right: &str) -> bool {
    if !H::INLINE_TEXT { return left == right; }
    let (a, b) = (left.as_bytes(), right.as_bytes());
    if a.len() != b.len() { return false; }
    #[inline]
    fn ends<const N: usize>(a: &[u8], b: &[u8]) -> bool {
        (a.first_chunk::<N>().unwrap() == b.first_chunk::<N>().unwrap()) &
        (a.last_chunk::<N>().unwrap() == b.last_chunk::<N>().unwrap())
    }
    match a.len() {
        4..=7 => ends::<4>(a, b),
        8..=INLINE_TEXT_BYTES => ends::<8>(a, b),
        _ => a == b,
    }
}"#

def trait (schema : List Record) (comparesText := false) : String :=
  let records := schema.flatMap fun r =>
    s!"type {rustName r.name};" :: r.fields.map fun f =>
      let output := match f.ty with | .host h => (ty h).replace "H::" "Self::" | .boolean => "bool" | _ => "u64"
      s!"fn {accessor schema r.name f.name}<'call>(x: &'call Self::{rustName r.name}) -> {output};"
  String.intercalate "\n" (["pub trait Host {"] ++ (if comparesText then ["const INLINE_TEXT: bool = false;"] else []) ++
    records ++ ["}"] ++ (if comparesText then [textSupport] else []))

def bounds (schema : List Record) : String :=
  if schema.isEmpty then "" else " where " ++ String.intercalate ", " (schema.map fun r => s!"H::{rustName r.name}: 'call")

def read (decl : Proc) (i : Nat) : String :=
  if decl.slots[i]!.ty.isHostBorrow then s!"v{i}.unwrap()" else s!"v{i}"

def operation (schema : List Record) (decl : Proc) (word : Vive.Core.IR.Arg → String) (op : Op)
    (next branch : String → String) (yes no : String) (bounded : Bool) : String := Id.run do
  let assign := fun dst value =>
    let rhs := if decl.slots[dst]!.ty.isHostBorrow then s!"Some({value})" else value
    s!"v{dst} = {rhs};"
  match op with
  | .field d s r m _ => return next (assign d s!"H::{accessor schema r m}({read decl s})")
  | .get d s i =>
    let item := if decl.slots[d]!.ty == .host .text then "item.as_str()" else "item"
    let view := read decl s
    if bounded then return next (s!"let item = &{view}[{word i} as usize]; " ++ assign d item)
    return s!"if let Some(item) = {view}.get({word i} as usize) " ++ "{ " ++ assign d item ++ " " ++ yes ++ " } " ++ no
  | .textEq a b =>
    if schema.isEmpty then return branch s!"{read decl a} == {read decl b}"
    return branch s!"vive_text_equal::<H>({read decl a}, {read decl b})"

end Vive.HostView.Rust
