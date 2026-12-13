-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.Comments
import Vive.Surface.Token
import Vive.Surface.Frame.TypeNames

/-! File-local spellings for nominal types and procedures. Both groups
    select individual names in the original scope before lowering. -/
namespace Vive.Source.LocalNames

open Surface.Frame (TypeNames)

private def members? : List String → Option (String × List String)
  | stem :: ":" :: names => some (stem,names)
  | stem :: names => if stem.endsWith ":" then some (stem.dropRight 1,names) else none
  | [] => none

def typeNamespace? (s : Substring) : Option String := do
  guard (RowHead.begins s ["namespace","types"])
  let ["namespace","types",name] := lineTokens s | none
  guard (Identifier.valid name)
  return name

def starts (s : Substring) :=
  (typeNamespace? s).isSome || RowHead.begins s ["private","type"] ||
    ((RowHead.begins s ["types"] || RowHead.begins s ["calls"]) && (members? (lineTokens s).tail!).isSome)

inductive Kind where
  | nominal | procedure
  deriving Inhabited, BEq

def Kind.description : Kind → String
  | .nominal => "type"
  | .procedure => "procedure"

structure Alias where
  kind : Kind
  name : String
  target : String
  site : Line
  deriving Inhabited

structure OwnedTypes where
  start : Nat := 0
  names : Surface.Frame.TypeBindings := {}
  deriving Inhabited

def OwnedTypes.name (types : OwnedTypes) (line : Nat) (raw : String) :=
  if types.start == 0 || line ≤ types.start then raw else types.names.getD raw raw

structure Scope where
  owned : OwnedTypes := {}
  aliases : Array Alias := #[]
  types : TypeNames := {}
  targets : Targets.Local := {}
  own : Std.HashSet String := {}
  deriving Inhabited

private def qualified (name : String) := (name.splitOn ".").all Surface.validName

private def group (site : Line) (kind : Kind) (words : List String) : Except String (List Alias) := do
  let message := s!"expected {site.words.head!} Prefix: Name ..."
  let some (stem,names) := members? words | site.problem message
  unless qualified stem do site.problem message
  let lead := if kind == .procedure then stem ++ "_" else stem
  if names == ["*"] then return [⟨kind,"*",lead,site⟩]
  unless !names.isEmpty && names.all Surface.validName do site.problem message
  return names.map fun name => ⟨kind,name,lead ++ name,site⟩

def parse (site : Line) : Except String (List Alias) :=
  match site.words with
  | "types" :: words => group site .nominal words
  | "calls" :: words => group site .procedure words
  | ["private","type",name,"=",target] =>
    if Surface.validName name && qualified target then pure [⟨.nominal,name,target,site⟩]
    else site.problem "expected private type Short = Name"
  | _ => site.problem "expected types Prefix: Name ..., calls prefix: name ... or private type Short = Name"

def nominal? (line : Line) : Option String :=
  let words := (nominalHeader line.words).2
  match (recordModifiers words).2.2 with
  | "packed" :: name :: _ | "struct" :: name :: _ => some (name.splitOn "<").head!
  | _ => TypeNames.declared? {header := {line with content := .text words}}

def nameCodes (published : String → String) (header : Line) : Line :=
  match header.words with
  | "codes" :: name :: tail =>
    let key := published name
    if key == name then header else {header with content := .text ("codes" :: key :: tail)}
  | _ => header

structure Inventory where
  stem : String := ""
  directives : Array Rows.Row := #[]
  nominal : Array String := #[]
  published : Array String := #[]
  members : Array (String × String) := #[]
  start : Nat := 0

private def Inventory.owned (i : Inventory) : OwnedTypes :=
  ⟨i.start, Std.HashMap.ofList i.members.toList⟩

private def Inventory.add (found : Inventory) (row : Rows.Row) : Inventory := Id.run do
  if starts row.slice then
    let found := {found with directives := found.directives.push row}
    if let some stem := typeNamespace? row.slice then return {found with stem, start := row.number}
    return found
  if let some name := nominal? ⟨row.number,lineTokens row.slice,none,1⟩ then
    let target := found.stem ++ name
    let published := if RowHead.begins row.slice ["pub"] then found.published.push target else found.published
    let found := {found with nominal := found.nominal.push target,published}
    if found.stem.isEmpty then return found
    return {found with members := found.members.push (name,target)}
  if !found.stem.isEmpty && (RowHead.begins row.slice ["codes"] || staticCodes row.slice) then
    let name := (lineTokens row.slice)[if staticCodes row.slice then 2 else 1]!
    return {found with members := found.members.push (name,found.stem ++ name)}
  return found

/-- The provider index and the local selections use the same declaration heads. -/
def inventory (src : String) (hidden : Std.HashSet Nat) :=
  Rows.foldHeaders src hidden Inventory.add {}

def owned (src : String) (hidden : Std.HashSet Nat) := (inventory src hidden).owned

private def Inventory.aliases (i : Inventory) (file : Option String) : Except String (Array Alias) := do
  let mut ownerSite := none
  let mut selected := #[]
  for row in i.directives do
    let site : Line := ⟨row.number,lineTokens row.slice,file,1⟩
    if let some stem := typeNamespace? row.slice then
      if ownerSite.isSome then site.problem "only one type namespace can be declared in a file"
      ownerSite := some site
      selected := selected.push ⟨.nominal,"*",stem,site⟩
    else
      selected := selected ++ (← parse site).toArray
  if let some site := ownerSite then
    for (n,key) in i.members do selected := selected.push ⟨.nominal,n,key,site⟩
  return selected

/-- Names chosen in this file take precedence over imported shorthand.
    Only actual declarations contribute exact names to another file. -/
def Inventory.lexicalTypes (i : Inventory) (file : String) : Except String (Std.HashSet String) := do
  let mut names := Std.HashSet.ofArray i.nominal
  for a in ← i.aliases (some file) do
    if a.kind == .nominal && a.name != "*" then names := names.insert a.name
  return names

/-- Resolve the whole file once before canonicalizing any declaration.
    Names on a later declaration participate in collision checks. -/
def read (file : Option String) (src : String) (hidden : Std.HashSet Nat) (types : TypeNames) :
    Except String Scope := do
  unless Rows.any src starts do return {}
  let names := inventory src hidden
  let own := Std.HashSet.ofArray names.nominal
  let mut scope : Scope := {own, owned := names.owned}
  let mut prefixes := []
  for alias in ← names.aliases file do
    if alias.name == "*" then
      match alias.kind with
      | .nominal =>
        if !prefixes.contains alias.target then prefixes := alias.target :: prefixes
      | .procedure =>
        if !scope.targets.prefixes.contains alias.target then
          scope := {scope with targets.prefixes := alias.target :: scope.targets.prefixes}
      continue
    let raw := if alias.site.words.head? == some "private" then scope.owned.names.getD alias.target alias.target else alias.target
    let target := if alias.kind == .nominal then types.resolve raw else raw
    if alias.site.words.head? == some "namespace" && scope.types.bindings[alias.name]? == some target then continue
    if scope.types.bindings.contains alias.name || scope.targets.selected.contains alias.name || scope.own.contains alias.name ||
        TypeNames.intrinsic alias.name || types.bindings[alias.name]?.any (· != target) then
      alias.site.problem s!"{alias.kind.description} name '{alias.name}' is already in scope"
    scope := {scope with aliases := scope.aliases.push {alias with target}}
    scope := match alias.kind with
      | .nominal => {scope with types := scope.types.insert alias.name target}
      | .procedure => {scope with targets.selected := scope.targets.selected.insert alias.name target}
  if prefixes.isEmpty then return scope
  let provider? := fun name =>
    if own.contains name then some name else types.bindings[name]? <|> types.provider? name
  return {scope with types := {scope.types with prefixes, provider?}}

/-- Imports have been bound before body elaboration. Validate even a
    declaration that no expression references. -/
def Scope.check (s : Scope) (hasType hasCall hasCode : String → Bool) : Except String Unit := do
  for a in s.aliases do
    if hasType a.name || (a.kind == .procedure && hasCall a.name) then
      a.site.problem s!"{a.kind.description} name '{a.name}' is already in scope"
    let known ← match a.kind with
      | .nominal => do
        if s.own.contains a.target || hasType a.target then pure true
        else if ["types","namespace"].contains a.site.words.head! && hasCode a.target then
          if hasCode a.name then a.site.problem s!"code family '{a.name}' is already in scope"
          pure true
        else pure false
      | .procedure => pure (hasCall a.target)
    unless known do a.site.problem s!"unknown {a.kind.description} '{a.target}'"

end Vive.Source.LocalNames

namespace Vive.Source.Bodies

def isNamespace (s : Substring) :=
  s.trimRight == "namespace".toSubstring || (RowHead.begins s ["namespace"] && (LocalNames.typeNamespace? s).isNone)

def namespaceHeader (path : String) (line : Nat) (s : Substring) : Except String (String × Option String) :=
  match lineTokens s with
  | ["namespace"] => pure ("",none)
  | ["namespace",name] =>
    if Identifier.valid name then pure (name ++ "_",none)
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"
  | ["namespace",name,"for",receiver] =>
    if Identifier.valid name && Identifier.valid receiver then pure (name ++ "_",some receiver)
    else Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace and receiver name"
  | _ => Surface.failAt path (Surface.Site.atPosition line 1) "S_SYNTAX" "expected a namespace name"

def namespacePrefix (path : String) (line : Nat) (s : Substring) : Except String String :=
  Prod.fst <$> namespaceHeader path line s

end Vive.Source.Bodies
