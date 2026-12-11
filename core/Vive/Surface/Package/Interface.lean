-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Hex
import Vive.Identifier.Qualified
import Vive.Surface.Intrinsic
import Vive.Source.Visibility
import Vive.Surface.Elaboration.Numeric
import Vive.Surface.Frame.TypeNames.Scope

/-! Logical package members, their physical names and the scope that resolves
    imported procedures and types. -/
namespace Vive.Surface.Package

abbrev Result := Except String

/-- Each component starts with a separator outside the UTF-8 hex alphabet. -/
def physicalName (parts : List String) : String :=
  parts.foldl (fun out part => part.toUTF8.foldl Core.ByteLiterals.appendHexByte (out.push '_')) "mixed"

/-- Shared procedure identity, also used for object-only packages. -/
def memberName (package module name : String) := physicalName [package,module,name]

/-- Required authored definition, parsed by the ordinary Source parser. It has no
    physical ABI until a downstream caller requests a checked closed instance. -/
structure SourceScheme where
  source : String
  unit : ParsedModule
  requirements : NumericRequirements
  deriving Inhabited

structure Member where
  name : Token
  public : Bool
  params : Array ParamDecl
  result : TypeRef
  effects : Array Token
  exits : Array ExitDecl
  deriving Inhabited

/-- Public API, declaration order and lexical aliases belong to one logical module.
    Keep the map for lookup and the member order for stable published interfaces. -/
structure Interface where
  package : String
  name : String
  path : String
  types : Std.HashMap String Decl := {}
  members : Std.HashMap String Member := {}
  schemes : Std.HashMap String SourceScheme := {}
  order : Array String := #[]
  forwards : Std.HashMap String Decl := {}
  /-- Lexical provenance, including file-private helpers, retained only during source admission. -/
  procedureSites : Std.HashMap String (String × Site) := {}
  privateFinalizers : Array String := #[]
  core : Std.HashMap String String := {}
  imports : Std.HashMap String String := {}
  /-- Exact declaring owners of qualified type references in a published interface. -/
  typeBindings : Std.HashMap String String := {}
  nominals : Frame.TypeBindings := {}
  carriers : Std.HashMap String String := {}
  residents : Std.HashMap String (String × Nat) := {}
  deriving Inhabited

def Interface.origin (m : Interface) := m.package ++ "/" ++ m.name

/-- A file-local procedure has a fourth component for its source path. -/
def unitSymbol (m : Interface) (path name : String) := physicalName [m.package,m.name,path,name]

def Interface.noteProcedure (m : Interface) (name path : String) (site : Site) (isPrivate : Bool) : Interface :=
  if isPrivate && m.procedureSites.contains name then m
  else {m with procedureSites := m.procedureSites.insert name (path,site)}

def Interface.procedureSite (m : Interface) (name : String) : String × Site :=
  m.procedureSites.getD name (m.path,Site.atPosition 0 0)

/-- A shared signature takes precedence over file-private declarations of the same name. -/
def Interface.privateSite? (m : Interface) (name : String) (external : Bool) : Option (String × Site) :=
  match m.members[name]? with
  | some f => if external && !f.public then some (m.procedureSite name) else none
  | none =>
    if m.core.contains name || m.forwards.contains name || m.types.contains name || m.schemes.contains name then none
    else m.procedureSites[name]?

def Interface.checkVisibility (m : Interface) (name caller : String) (site : Site) (external : Bool) : Result Unit := do
  if let some (path,decl) := m.privateSite? name external then
    let atDecl := if decl.line == 0 then path else s!"{path}:{decl.line}:{decl.column}"
    failAt caller site "S_VISIBILITY" (Source.privateMemberMessage "procedure" (m.name ++ "." ++ name) atDecl)

/-- Shared contracts and physical implementations resolve a qualifier
    to the same import even when several source units repeat it. -/
def bindImport (path : String) (site : Site) (imports : Std.HashMap String String)
    (alias name : String) : Result (Std.HashMap String String) := do
  if let some error := Source.qualifierError? alias then failAt path site "S_IMPORT" error
  if let some prior := imports[alias]? then
    if prior != name then
      failAt path site "S_IMPORT" s!"ambiguous import qualifier '{alias}' for '{prior}' and '{name}'. Give each a distinct alias."
  return imports.insert alias name

def Interface.insertMember (m : Interface) (f : Member) : Result Interface := do
  if m.members.contains f.name.text || m.forwards.contains f.name.text || m.schemes.contains f.name.text then throw s!"{m.path}:{f.name.line}: duplicate shared declaration {f.name.text}"
  return {m with members := m.members.insert f.name.text f, order := m.order.push f.name.text}

def declaredMember (path : String) (d : Decl) (f : FunctionDecl) : Result Member := do
  let some result := f.result | failAt path d.name.toSite "S_SIGNATURE" "a shared procedure needs a result contract"
  if f.params.any (·.type.isNone) then failAt path d.name.toSite "S_SIGNATURE" "a shared parameter requires an explicit type"
  return ⟨d.name,d.isPublic,f.params,result,f.effects.getD #[],f.exits⟩

def textToken (text : String) : Token := (Site.atPosition 0 0).token text

/-- Both unqualified imports of unique modules and package-qualified imports select
    the original module identity. A local module shadows imported short names. -/
structure Scope where
  modules : Std.HashMap String Interface := {}
  names : Std.HashMap String (List String) := {}
  deriving Inhabited

def Interface.qualifiedName (m : Interface) := m.package.takeWhile (· != '@') ++ "." ++ m.name

/-- The index retains only the highest-priority dependency spellings.
    Ties stay ambiguous. Entries under a key are either all qualified
    or all short, so the first supplier determines their priority. -/
def Scope.dependencyChoices (s : Scope) (name origin : String) (qualified : Bool) : List String :=
  match s.names.getD name [] with
  | [] => [origin]
  | choices@(first :: _) =>
    let priorQualified := s.modules[first]?.any (·.qualifiedName == name)
    if priorQualified == qualified then
      -- An origin absent from the registry cannot occur in a provider list.
      if s.modules.contains origin then choices.insert origin else origin :: choices
    else if qualified then [origin] else choices

/-- An authored local module owns its exact name, including a dotted
    name that is also another module's generated package qualifier. -/
@[inline] def Scope.qualify (s : Scope) (m : Interface) (localModule : Bool) :=
  let alias := m.qualifiedName
  if localModule && s.modules.contains (m.package ++ "/" ++ alias) then s.names
  else s.names.insert alias (if localModule then [m.origin] else s.dependencyChoices alias m.origin true)

def Scope.add (s : Scope) (m : Interface) (localModule : Bool) : Scope :=
  -- Read the short-name index before consuming it in the two inserts.
  let short := if localModule then [m.origin] else s.dependencyChoices m.name m.origin false
  let names := s.qualify m localModule
  {modules := s.modules.insert m.origin m, names := names.insert m.name short}

def Scope.module? (s : Scope) (name : String) : Result Interface := do
  match s.names.getD name [] with
  | [k] => return s.modules[k]!
  | [] => throw s!"unknown imported module {name}"
  | owners =>
    let candidates := owners.map fun k =>
      let m := s.modules[k]!
      let alternate := if name == m.name then m.qualifiedName else m.name
      if s.names.getD alternate [] == [k] then s!"{k} (import {alternate})" else k
    let providers := String.intercalate ", " candidates.mergeSort
    throw s!"ambiguous imported module {name}. Providers include {providers}. Use a unique import path or align dependency versions."

abbrev qualified := Identifier.qualified

/-- A qualified nominal may carry its defining module's exact origin.
    An archived type binding also refers to an origin in this registry.
    Source qualifiers use the declaring module's lexical imports. -/
def Scope.binding? (s : Scope) (m : Interface) (qualifier : String) : Result Interface := do
  if let some owner := s.modules[qualifier]? then return owner
  if let some origin := m.typeBindings[qualifier]? then
    let some owner := s.modules[origin]? | throw s!"unknown imported type owner {origin}"
    return owner
  s.module? (m.imports.getD qualifier qualifier)

def Scope.type (s : Scope) (m : Interface) (name : String) : Result (Interface × Decl) := do
  if let some (alias,n) := qualified name then
    let other ← s.binding? m alias
    if let some d := other.types[n]? then if d.isPublic then return (other,d)
  if let some d := m.types[name]? then return (m,d)
  let reason := if name.contains '.' then "unknown or private shared type" else "unknown type"
  throw s!"{reason} {name} in {m.origin}"

/-- The declaring module may provide a nominal with a view type's
    ordinary spelling. An exact origin selects the original context. -/
def Interface.builtin (m : Interface) (label : String) :=
  (Intrinsic.lookup? label m.types.contains).isSome

def Scope.builtin? (s : Scope) (m : Interface) (name : String) : Option (Interface × String) := do
  if m.builtin name then return (m,name)
  unless name.contains '/' do none
  let (origin,label) ← qualified name
  let owner ← s.modules[origin]?
  if owner.builtin label then return (owner,label)
  none

def builtinSpelling (here owner : Interface) (name : String) :=
  if here.builtin name then name else owner.origin ++ "." ++ name

end Vive.Surface.Package
