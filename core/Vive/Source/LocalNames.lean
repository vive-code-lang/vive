-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.Comments
import Vive.Surface.Token
import Vive.Surface.Frame.TypeNames

/-! Header names required before elaborating procedures. -/
namespace Vive.Source.LocalNames

open Surface.Frame (TypeNames)

def starts (s : Substring) := RowHead.begins s ["methods"]

def select (site : Line) (methods : Targets.Methods) : Except String Targets.Methods := do
  let mut methods := methods
  for item in (" ".intercalate site.words.tail |>.splitOn ",") do
    let error := "expected methods NAME [as NAME], ..."
    let (target,name) ← match lineTokens item.toSubstring with
      | [target] => pure (target,(target.splitOn ".").getLast!)
      | [target,"as",name] => pure (target,name)
      | _ => site.problem error
    unless (target.splitOn ".").all Surface.validName && Surface.validName name do site.problem error
    if let some (first,_) := methods[name]? then
      site.problem s!"method '{name}' already selects '{first}'. Give '{target}' a different name with 'as'."
    methods := methods.insert name (target,site)
  return methods

def nominal? (line : Line) : Option String :=
  let words := (nominalHeader line.words).2
  match (recordModifiers words).2.2 with
  | "dynamic" :: name :: _ => some (name.takeWhile fun c => c.isAlphanum || c == '_')
  | "packed" :: name :: _ => some (name.splitOn "<").head!
  | _ => TypeNames.declared? {header := {line with content := .text words}}

def nameCodes (published : String → String) (header : Line) : Line :=
  match header.words with
  | "codes" :: name :: tail =>
    let key := published name
    if key == name then header else {header with content := .text ("codes" :: key :: tail)}
  | _ => header

abbrev Members := Array (String × Bool)

structure Inventory where
  nominal : Members := #[]
  codes : Members := #[]
  tables : Members := #[]
  inputs : Array String := #[]
  maps : Members := #[]

def Inventory.add (found : Inventory) (site : Line) (public_ : Bool) : Inventory := Id.run do
  let words := if site.words.head? == some "pub" then site.words.tail else site.words
  match words with
  | "signature" :: name :: _ =>
    if !public_ then return found
    let n := name.takeWhile fun c => c.isAlphanum || c == '_'
    return {found with inputs := found.inputs.push n}
  | "map" :: name :: _ => return {found with maps := found.maps.push (name,public_)}
  | "codes" :: name :: _ | "static" :: "codes" :: name :: _ =>
    return {found with codes := found.codes.push (name,public_)}
  | "table" :: name :: _ :: "offsets" :: offsets :: _ =>
    return {found with tables := (found.tables.push (name,public_)).push (offsets,public_)}
  | "table" :: name :: _ | "static" :: "table" :: name :: _ =>
    return {found with tables := found.tables.push (name,public_)}
  | _ =>
    let some name := nominal? site | return found
    let found := {found with nominal := found.nominal.push (name,public_)}
    let (hidden,_,kind :: _) := recordModifiers (nominalHeader site.words).2 | return found
    if kind != "variant" then return found
    return {found with codes := found.codes.push (name,public_ && !hidden)}

def inventory (src : String) (hidden : Std.HashSet Nat) :=
  Rows.foldHeaders src hidden (fun (out : Inventory) row =>
    let words := lineTokens row.slice
    out.add ⟨row.number,words,none,1⟩ (words.head? == some "pub")) {}

end Vive.Source.LocalNames

namespace Vive.Source.Bodies

def isNamespace (s : Substring) :=
  s.front == 'n' && (s == "namespace".toSubstring || RowHead.begins s ["namespace"])

/-- The declaration renderer emits this row at a namespace dedent. -/
def namespaceEnd := "end namespace"

def isNamespaceEnd (s : Substring) := s == namespaceEnd.toSubstring

def namespacePrefix (path : String) (line : Nat) (s : Substring) : Except String String :=
  match lineTokens s with
  | ["namespace"] => pure ""
  | ["namespace",name] =>
    if Identifier.valid name then pure (name ++ "_")
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"
  | _ => Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"

end Vive.Source.Bodies
