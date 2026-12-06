-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.HeaderKinds
import Vive.Surface.Syntax
import Vive.Surface.Frame.TypeNames

/-! File-local names for nominal types. Header and body readers substitute
    canonical names through the ordinary lexical type map. -/
namespace Vive.Source.LocalTypes

open Surface.Frame (TypeNames)

def starts (s : Substring) :=
  RowHead.begins s ["types"] || RowHead.begins s ["private","type"]

structure Alias where
  name : String
  target : String
  site : Line
  deriving Inhabited

structure Scope where
  aliases : Array Alias := #[]
  names : TypeNames := {}
  own : Std.HashSet String := {}
  deriving Inhabited

private def qualified (name : String) := (name.splitOn ".").all Surface.validName

private def group (site : Line) (stem : String) (names : List String) : Except String (List Alias) := do
  unless qualified stem && !names.isEmpty && names.all Surface.validName do
    site.problem "expected types Prefix: Name ..."
  return names.map fun name => ⟨name,stem ++ name,site⟩

def parse (site : Line) : Except String (List Alias) :=
  match site.words with
  | "types" :: stem :: ":" :: names => group site stem names
  | "types" :: stem :: names =>
    if stem.endsWith ":" then group site (stem.dropRight 1) names
    else site.problem "expected types Prefix: Name ..."
  | ["private","type",name,"=",target] =>
    if Surface.validName name && qualified target then pure [⟨name,target,site⟩]
    else site.problem "expected private type Short = Name"
  | _ => site.problem "expected types Prefix: Name ... or private type Short = Name"

private def intrinsic (name : String) : Bool :=
  match Core.parseTy [] name with
  | .ok (.named ..) => name == "Word"
  | _ => true

private def nominal? (row : Rows.Row) : Option String :=
  if row.slice.front.isWhitespace then none else
  let line : Line := ⟨row.number,lineTokens row.slice,none,1⟩
  if starts row.slice then none
  else match (recordModifiers line.words).2.2 with
    | "host" :: name :: _ | "struct" :: name :: _ => some (name.splitOn "<").head!
    | _ => TypeNames.declared? {header := line}

/-- Resolve the whole file once before canonicalizing any declaration.
    Names on a later declaration participate in collision checks. -/
def read (file : Option String) (src : String) (hidden : Std.HashSet Nat) (types : TypeNames) :
    Except String Scope := do
  let rows := Rows.collectWith src (fun r => if starts r.slice && !hidden.contains r.number then some r else none) {} #[]
  if rows.isEmpty then return {}
  let declared := Rows.collectWith src (fun r => if hidden.contains r.number then none else nominal? r) {} #[]
  let mut scope : Scope := {own := .ofArray declared}
  for row in rows do
    let site : Line := ⟨row.number,lineTokens row.slice,file,1⟩
    for alias in ← parse site do
      let target := types.resolve alias.target
      if scope.names.contains alias.name || scope.own.contains alias.name || intrinsic alias.name ||
          types[alias.name]?.any (· != target) then
        site.problem s!"type name '{alias.name}' is already in scope"
      scope := {scope with aliases := scope.aliases.push {alias with target}, names := scope.names.insert alias.name target}
  return scope

/-- Imports have been bound before body elaboration. Validate even a
    declaration that no expression references. -/
def Scope.check (s : Scope) (visible : String → Bool) : Except String Unit := do
  for a in s.aliases do
    if visible a.name then a.site.problem s!"type name '{a.name}' is already in scope"
    unless s.own.contains a.target || visible a.target do
      a.site.problem s!"unknown type '{a.target}'"

end Vive.Source.LocalTypes
