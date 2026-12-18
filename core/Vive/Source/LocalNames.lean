-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Source.Rows
import Vive.Source.Comments
import Vive.Surface.Token
import Vive.Surface.Frame.TypeNames

/-! Header names required before elaborating procedures. -/
namespace Vive.Source.Bodies

def isNamespace (s : Substring) := RowHead.startsWord s "namespace"

/-- The declaration renderer emits this row at a namespace dedent. -/
def namespaceEnd := "end namespace"

def isNamespaceEnd (s : Substring) := (RowHead.dropPrefix? s namespaceEnd).any Substring.isEmpty

def namespacePrefix (path : String) (line : Nat) (s : Substring) : Except String String :=
  match lineTokens s with
  | ["namespace"] => pure ""
  | ["namespace",name] =>
    if Identifier.valid name then pure (name ++ "_")
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"
  | _ => Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"

end Vive.Source.Bodies

namespace Vive.Source.LocalNames

open Surface.Frame (TypeNames)

def starts (s : Substring) := RowHead.begins s ["methods"]

def select (site : Line) (methods : Targets.Methods) : Except String Targets.Methods := do
  let mut methods := methods
  for item in (" ".intercalate site.words.tail |>.splitOn ",") do
    let error := "expected methods NAME [as NAME], ..."
    let (target,name) ← match lineTokens item.toSubstring with
      | [target] => pure (target,Identifier.short target)
      | [target,"as",name] => pure (target,name)
      | _ => site.problem error
    unless validMemberPath target && validMember name do
      Surface.failAt (site.file.getD "<source>") (Surface.Site.atPosition site.number site.column)
        "S_SYNTAX" "expected a method name. Quote each hyphenated name with backticks."
    let name := memberName name
    let target := labelPath target
    if let some (first,_) := methods[name]? then
      site.problem s!"method '{name}' already selects '{first}'. Give '{target}' a different name with 'as'."
    methods := methods.insert name (target,site)
  return methods

private def nominal? (kind name : String) : Option String :=
  match kind with
  | "frame" => some (memberName name)
  | "dynamic" => some (memberName (name.takeWhile fun c => c != '=' && c != '<'))
  | "packed" => some (memberName (Targets.name name))
  | _ => (TypeNames.declaredName? kind name).map memberName

def nameCodes (published : String → String) (header : Line) : Line :=
  match header.words with
  | "codes" :: name :: tail =>
    let key := published name
    if key == name then header else {header with content := .text ("codes" :: key :: tail)}
  | _ => header

/-- Name, visibility and row of each declaration. -/
abbrev Members := Array (String × Bool × Rows.HeaderRow)

structure Catalog where
  public_ : Array Rows.HeaderRow := #[]
  private_ : Array Rows.HeaderRow := #[]

def Catalog.add (rows : Catalog) (r : Rows.HeaderRow) (visible : Bool) :=
  if visible then {rows with public_ := rows.public_.push r}
  else {rows with private_ := rows.private_.push r}

structure Inventory where
  catalog : Catalog := {}
  nominal : Members := #[]
  frames : Array String := #[]
  codes : Members := #[]
  tables : Members := #[]
  inputs : Members := #[]

/-- A change of row can change the issuer, while leaving every binding intact. -/
def Inventory.sameNames (a b : Inventory) :=
  let same := fun (x y : Members) => x.isEqv y fun m n => m.1 == n.1 && m.2.1 == n.2.1
  a.frames == b.frames && same a.nominal b.nominal && same a.codes b.codes && same a.tables b.tables && same a.inputs b.inputs

/-- Group markers and function headers introduce no catalog entries. -/
@[inline] def candidate (row : Substring) :=
  !Bodies.functionHead row && !Bodies.isNamespace row && !Bodies.isNamespaceEnd row

def Inventory.add (found : Inventory) (row : Rows.HeaderRow) : Inventory := Id.run do
  unless candidate row.slice do return found
  let raw := lineTokens row.slice
  let public_ := raw.head? == some "pub"
  let words := if public_ then raw.tail else raw
  match words with
  | "signature" :: name :: rest =>
    let n := if name.front == '`' then (name.drop 1).takeWhile (· != '`')
      else name.takeWhile fun c => c.isAlphanum || c == '_'
    if n.isEmpty || name.startsWith "edit:" || name == "edit" && rest.head?.any (·.startsWith ":") then return found
    return {found with inputs := found.inputs.push (n,public_,row)}
  | "codes" :: name :: _ | "static" :: "codes" :: name :: _ =>
    let name := memberName name
    return {found with codes := found.codes.push (name,public_,row),catalog := found.catalog.add row public_}
  | "table" :: name :: tail =>
    let tables := found.tables.push (memberName name,public_,row)
    let _ :: "offsets" :: offsets :: _ := tail | return {found with tables}
    return {found with tables := tables.push (offsets,public_,row)}
  | "static" :: "table" :: name :: _ =>
    let tables := found.tables.push (memberName name,public_,row)
    return {found with tables,catalog := found.catalog.add row public_}
  | _ =>
    let header := (nominalHeader raw).2
    let (_,_,kind :: raw :: _) := recordModifiers header | return found
    let some name := nominal? kind raw | return found
    let found := {found with nominal := found.nominal.push (name,public_,row)}
    if kind == "frame" then return {found with frames := found.frames.push name}
    if kind != "variant" then return found
    let visible := public_ && header.head? != some "private"
    -- A physical Core private variant has no Surface case family.
    let catalog := if words.head? == some "private" then found.catalog else found.catalog.add row visible
    return {found with codes := found.codes.push (name,visible,row),catalog}

def inventory (src : String) := Rows.foldHeaders src Inventory.add {}

end Vive.Source.LocalNames
