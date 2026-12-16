-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Imports
import Vive.Source.Exports.Data
import Vive.ControlFlow.Forest

/-! File and package names share an export table. Re-exports give existing
    declarations another name without changing their identities. -/
namespace Vive.Source

namespace FileExports

@[inline] private def callable (s : FileExports) (name : String) :=
  s.procedures.contains name || s.protocols.contains name ||
    (!s.templates.isEmpty && (s.templates.contains name || s.templates.contains (".." ++ name)))

def contains (s : FileExports) (name : String) :=
  s.callable name || s.nominals.contains name || s.codes.contains name || s.tables.contains name

/-- Most files leave several declaration groups empty. Reuse the
    larger index, giving incoming declarations priority. -/
@[inline] def overlay (dest src : Std.HashMap String α) :=
  if src.isEmpty then dest else if dest.isEmpty then src else
  if dest.size < src.size then dest.fold (fun out n v => out.insertIfNew n v) src else dest.union src

@[inline] private def update (dest src : FileExports) (f : Symbols → Symbols → Symbols)
    (protocols : Protocols) : FileExports :=
  {dest with
    tables := f dest.tables src.tables
    procedures := f dest.procedures src.procedures, nominals := f dest.nominals src.nominals
    templates := f dest.templates src.templates, codes := f dest.codes src.codes
    protocols,inherent := overlay dest.inherent src.inherent}

def merge (dest src : FileExports) :=
  dest.update src overlay (overlay dest.protocols src.protocols)

/-- Build methods from declarations of one owner before adding imports.
    Neither a re-export nor a type alias can introduce a method on its target. -/
def indexMethods (src : FileExports) : FileExports :=
  if src.nominals.isEmpty then src else
  let inherent := src.procedures.fold (init := src.inherent) fun groups name target =>
    foldPrefixes name '_' groups fun p acc =>
      match src.nominals[name.extract 0 p]? with
      | none => acc
      | some id => acc.alter id fun xs =>
        some ((xs.getD {}).insert (name.extract (p + '_') name.endPos) target)
  {src with inherent}

/-- An input group uses the same authored name as a template but occupies
    its own slot under the internal `..` prefix. -/
def qualify (dest src : FileExports) (alias : String) : FileExports :=
  let stem := alias ++ "."
  let add := fun (out members : Symbols) => members.fold (fun acc n target =>
    let key := if n.startsWith ".." then ".." ++ alias ++ "." ++ n.drop 2 else stem ++ n
    acc.insert key target) out
  let protocols := src.protocols.fold (fun acc n methods => acc.insert (stem ++ n) methods) dest.protocols
  dest.update src add protocols

@[inline] private def put (out : Std.HashMap String α) (label : String) (value : Option α) :=
  value.elim out (out.insert label)

def select (dest src : FileExports) (name local_ : String) : FileExports :=
  let nominal := src.nominals[name]?
  let inherent := nominal.elim dest.inherent fun id => put dest.inherent id src.inherent[id]?
  let templates := if src.templates.isEmpty then dest.templates else
    put (put dest.templates local_ src.templates[name]?) (".." ++ local_) src.templates[".." ++ name]?
  let members := src.protocols[name]?
  let procedures := put dest.procedures local_ src.procedures[name]?
  let procedures := (members.getD []).foldl (fun acc m =>
    put acc (local_ ++ "_" ++ m) src.procedures[name ++ "_" ++ m]?) procedures
  {dest with
    tables := put dest.tables local_ src.tables[name]?
    inherent,procedures,templates,codes := put dest.codes local_ src.codes[name]?
    nominals := put dest.nominals local_ nominal, protocols := put dest.protocols local_ members}

end FileExports

/-- File imports are top-level directives. Report failures at the directive
    even when loading the requested file fails before it can be parsed. -/
def importSite (file : String) (line : Nat) := s!"{file}:{line}:1: S_IMPORT"

structure Selection where
  source : String
  name : String
  local_ : String
  site : String
  deriving Inhabited

/-- Files of one manifest unit already publish each sibling's original name. -/
def Selection.sameMember (s : Selection) (owner : String) : Bool :=
  s.source == owner && s.name == s.local_

def Selection.conflict (s : Selection) (name : String) :=
  s!"{s.site}: import selection '{name}' conflicts with a local declaration"

structure ImportScope where
  qualifiers : Symbols := {}
  labels : Symbols := {}
  sites : Array (String × Nat) := #[]
  selected : Array Selection := #[]
  selectedNames : Std.HashSet String := {}
  deriving Inhabited

/-- Public edges carry individual names. Only re-exports of that same
    declaration need ordering, even in a cycle of file dependencies. -/
structure ImportPlan where
  scopes : Std.HashMap String ImportScope := {}
  forwarding : Array (String × Selection) := #[]
  deriving Inhabited

def ImportPlan.add (plan : ImportPlan) (file owner : String)
    (imports : Array (FileImport × String)) (route : FileImport → String → String × String) :
    Except String ImportPlan := do
  let mut scope : ImportScope := {}
  let mut forwarding := plan.forwarding
  let mut taken : Std.HashSet String := {}
  for (row,dep) in imports do
    let some alias := row.alias | continue
    let (source,label) := route row dep
    let site := importSite file row.line
    if scope.qualifiers[alias]?.any (· != source) then throw s!"{site}: duplicate import qualifier '{alias}'"
    scope := {scope with qualifiers := scope.qualifiers.insert alias source,
                         labels := scope.labels.insert alias label, sites := scope.sites.push (alias,row.line)}
    for (name,local_) in row.selected do
      let (used,next) := taken.containsThenInsert local_
      taken := next
      if used then throw s!"{site}: duplicate import selection '{local_}'"
      let member : Selection := {source,name,local_,site}
      scope := {scope with selected := scope.selected.push member}
      if row.public_ && !member.sameMember owner then forwarding := forwarding.push (owner,member)
  return {scopes := plan.scopes.insert file {scope with selectedNames := taken},forwarding}

def ImportPlan.order (plan : ImportPlan) : Except String ImportPlan := do
  if plan.forwarding.isEmpty then return plan
  let mut keys : Std.HashMap (String × String) Nat := {}
  for ((owner,d),i) in plan.forwarding.zipIdx do
    let (used,next) := keys.containsThenInsert (owner,d.local_) i
    keys := next
    if used then throw s!"{d.site}: duplicate export '{d.local_}'"
  let graph := plan.forwarding.map fun (_,d) => keys[(d.source,d.name)]?.toList
  if graph.all List.isEmpty then return plan
  let mut forwarding := #[]
  for group in (ControlFlow.components? graph).get! do
    let i := group.head!
    let (owner,d) := plan.forwarding[i]!
    unless group.length == 1 && !graph[i]!.contains i do
      throw s!"{d.site}: cyclic re-export of '{d.local_}'"
    forwarding := forwarding.push (owner,d)
  return {plan with forwarding}

/-- Run this projection as headers become available. Final binding below
    checks that every requested member has an exported declaration. -/
def ImportPlan.publish (plan : ImportPlan) (units : ExportIndex) : ExportIndex := Id.run do
  let expose := fun (index : ExportIndex) owner (d : Selection) src =>
    index.alter owner fun old => some ((old.getD {}).select src d.name d.local_)
  let mut index := units
  -- An interface introduces method names absent from the explicit edge graph.
  -- Publish them first, then carry every declaration sharing each selected name.
  if plan.forwarding.size > 1 && units.values.any (fun api => !api.protocols.isEmpty) then
    for (owner,d) in plan.forwarding do
      let src := index.getD d.source {}
      if src.protocols.contains d.name then index := expose index owner d src
  for (owner,d) in plan.forwarding do
    index := expose index owner d (index.getD d.source {})
  return index

abbrev QualifiedImports (units : ExportIndex) := Std.DHashMap (String × String)
  fun k => {ns // ns = ({} : FileExports).qualify (units.getD k.2 {}) k.1}

/-- Only materialize a scope if multiple clients use the same qualifier
    for the same source. Exact selections remain file-local. -/
def ImportPlan.sharedImports (plan : ImportPlan) (units : ExportIndex) : QualifiedImports units := Id.run do
  if plan.scopes.size < 2 then return {}
  let mut seen : Std.HashSet (String × String) := .emptyWithCapacity plan.scopes.size
  let mut views : QualifiedImports units := {}
  for (_,scope) in plan.scopes do
    if scope.qualifiers.isEmpty then continue
    for key in scope.qualifiers do
      let (used,next) := seen.containsThenInsert key
      seen := next
      if used && !views.contains key then
        views := views.insert key ⟨({} : FileExports).qualify (units.getD key.2 {}) key.1,rfl⟩
  return views

def QualifiedImports.add (views : QualifiedImports units) (dst : FileExports) (alias dep : String) : FileExports :=
  match views.get? (alias,dep) with
  | none => dst.qualify (units.getD dep {}) alias
  | some api => dst.merge api.val

def ImportScope.bind (scope : ImportScope) (units : ExportIndex) (initial : FileExports := {})
    (shared : QualifiedImports units := {}) : FileExports :=
  let qualified := scope.qualifiers.fold shared.add initial
  scope.selected.foldl (fun acc d => acc.select (units.getD d.source {}) d.name d.local_) qualified

/-- A catalog selects its columns along with its integer tags. Direct
    declarations allow an independent nominal under the same name. -/
private def codeWithNominal (codes types : FileExports) (family name : String) :=
  codes.codes.contains family && types.nominals.contains name &&
  !codes.nominals.contains family && !types.codes.contains name && !types.tables.contains name &&
  !codes.callable family && !types.callable name

private def FileExports.conflicts (dest src : FileExports) (name target : String) :=
  dest.contains name && !(codeWithNominal src dest target name || codeWithNominal dest src name target)

/-- A group selects each worker under the new qualifier. Check its
    identity after all selections and sibling re-exports are known. -/
def ImportScope.check (scope : ImportScope) (units : ExportIndex) (file owner : String)
    (shared own lexical : FileExports) (descriptor : String → Bool) : Except String Unit := do
  for d in scope.selected do
    let src := units.getD d.source {}
    unless src.contains d.name do throw s!"{d.site}: '{d.source}' does not export '{d.name}'"
    if d.local_ != d.name && src.nominals[d.name]?.any (fun key => Core.reservedTypeName d.local_ && !descriptor key) then
      throw s!"{d.site}: reserved type name '{d.local_}'. Choose another import name."
    for suffix in "" :: (src.protocols.getD d.name []).map ("_" ++ ·) do
      let name := d.local_ ++ suffix
      if own.conflicts src name d.name || (!d.sameMember owner && shared.conflicts src name d.name) then
        throw (d.conflict name)
      if let some target := src.procedures[d.name ++ suffix]? then
        if lexical.procedures[name]? != some target then
          throw s!"{d.site}: conflicting import selection '{name}'"
  -- Siblings see their module's public groups without another import.
  if file != owner then
    let exported := units.getD owner {}
    for (group,members) in exported.protocols do
      for member in members do
        let name := group ++ "_" ++ member
        if lexical.procedures[name]? != exported.procedures[name]? then
          throw s!"{file}: '{name}' conflicts with interface member '{group}.{member}'"

  for (alias,line) in scope.sites do
    if lexical.protocols.contains alias || lexical.nominals[alias]?.any (!descriptor ·) then
      throw s!"{importSite file line}: qualifier '{alias}' names a type or interface. Rename the qualifier with 'as'."

end Vive.Source
