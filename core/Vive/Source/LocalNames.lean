-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.HeaderKinds
import Vive.Surface.Syntax
import Vive.Surface.Frame.TypeNames

/-! File-local spellings for nominal types and procedures. Both groups
    select individual names in the original scope before lowering. -/
namespace Vive.Source.LocalNames

open Surface.Frame (TypeNames)

private def members? : List String → Option (String × List String)
  | stem :: ":" :: names => some (stem,names)
  | stem :: names => if stem.endsWith ":" then some (stem.dropRight 1,names) else none
  | [] => none

def starts (s : Substring) :=
  RowHead.begins s ["private","type"] ||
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

structure Scope where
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

private def nominal? (row : Rows.Row) : Option String :=
  if row.slice.front.isWhitespace then none else
  let line : Line := ⟨row.number,lineTokens row.slice,none,1⟩
  if starts row.slice then none
  else match (recordModifiers line.words).2.2 with
    | "host" :: name :: _ | "struct" :: name :: _ => some (name.splitOn "<").head!
    | _ => TypeNames.declared? {header := line}

def declared (src : String) (hidden : Std.HashSet Nat) : Array String :=
  Rows.collectWith src (fun r => if hidden.contains r.number then none else nominal? r) {} #[]

/-- Resolve the whole file once before canonicalizing any declaration.
    Names on a later declaration participate in collision checks. -/
def read (file : Option String) (src : String) (hidden : Std.HashSet Nat) (types : TypeNames) :
    Except String Scope := do
  let rows := Rows.collectWith src (fun r => if starts r.slice && !hidden.contains r.number then some r else none) {} #[]
  if rows.isEmpty then return {}
  let own := Std.HashSet.ofArray (declared src hidden)
  let mut scope : Scope := {own}
  let mut prefixes := []
  for row in rows do
    let site : Line := ⟨row.number,lineTokens row.slice,file,1⟩
    for alias in ← parse site do
      if alias.name == "*" then
        match alias.kind with
        | .nominal =>
          if !prefixes.contains alias.target then prefixes := alias.target :: prefixes
        | .procedure =>
          if !scope.targets.prefixes.contains alias.target then
            scope := {scope with targets.prefixes := alias.target :: scope.targets.prefixes}
        continue
      let target := if alias.kind == .nominal then types.resolve alias.target else alias.target
      if scope.types.bindings.contains alias.name || scope.targets.selected.contains alias.name || scope.own.contains alias.name ||
          TypeNames.intrinsic alias.name || types.bindings[alias.name]?.any (· != target) then
        site.problem s!"{alias.kind.description} name '{alias.name}' is already in scope"
      scope := {scope with aliases := scope.aliases.push {alias with target}}
      scope := match alias.kind with
        | .nominal => {scope with types := scope.types.insert alias.name target}
        | .procedure => {scope with targets.selected := scope.targets.selected.insert alias.name target}
  if prefixes.isEmpty then return scope
  let provider? := fun name =>
    if own.contains name then some name else types.bindings[name]? <|> types.provider? name
  return {scope with types := {scope.types with prefixes, provider?}}

/-- Consult the expanded spellings so this includes type occurrences in
    headers and inferred constructors as well as ordinary annotations. -/
def Scope.typeQueries (s : Scope) (text : String) (seen : Std.HashSet String) : Std.HashSet String := Id.run do
  let types := s.types
  if types.prefixes.isEmpty then return seen
  let mut queries := seen
  let mut names : Std.HashSet String := {}
  for name in text.split (fun c => !c.isAlphanum && c != '_') do
    if !Surface.validName name || names.contains name then continue
    names := names.insert name
    if types.bindings.contains name || TypeNames.intrinsic name then continue
    if (types.provider? name).isSome then continue
    for stem in types.prefixes do
      let candidate := stem ++ name
      queries := queries.insert candidate
      if (types.provider? candidate).isSome then queries := queries.insert name
  return queries

/-- Imports have been bound before body elaboration. Validate even a
    declaration that no expression references. -/
def Scope.check (s : Scope) (hasType hasCall : String → Bool) : Except String Unit := do
  for a in s.aliases do
    if hasType a.name || (a.kind == .procedure && hasCall a.name) then
      a.site.problem s!"{a.kind.description} name '{a.name}' is already in scope"
    let known := match a.kind with
      | .nominal => s.own.contains a.target || hasType a.target
      | .procedure => hasCall a.target
    unless known do a.site.problem s!"unknown {a.kind.description} '{a.target}'"

end Vive.Source.LocalNames
