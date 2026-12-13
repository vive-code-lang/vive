-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Imports
import Vive.ControlFlow.Forest

/-! File and package names share an export table. Re-exports give existing
    declarations another name without changing their identities. -/
namespace Vive.Source

abbrev Symbols := Std.HashMap String String

structure FileExports where
  procedures : Symbols := {}
  nominals : Symbols := {}
  templates : Symbols := {}
  codes : Symbols := {}
  tables : Symbols := {}
  protocols : Std.HashMap String (List String) := {}
  /-- Canonical receiver ID → member → worker. Aliases preserve this map. -/
  inherent : Std.HashMap String Symbols := {}
  /-- Method selections belong to a template's defining file. -/
  methods : Symbols := {}
  deriving Inhabited

namespace FileExports

def contains (s : FileExports) (name : String) :=
  s.procedures.contains name || s.nominals.contains name || s.templates.contains name ||
    s.templates.contains (".." ++ name) || s.codes.contains name || s.tables.contains name || s.protocols.contains name

@[inline] private def update (dest src : FileExports) (f : Symbols → Symbols → Symbols)
    (templates := f) : FileExports :=
  ⟨f dest.procedures src.procedures, f dest.nominals src.nominals, templates dest.templates src.templates,
   f dest.codes src.codes, f dest.tables src.tables,dest.protocols,dest.inherent,dest.methods⟩

def merge (dest src : FileExports) :=
  {dest.update src (·.insertMany ·) with
     protocols := dest.protocols.insertMany src.protocols
     inherent := dest.inherent.insertMany src.inherent}

/-- Build methods from declarations of one owner before adding imports.
    Neither a re-export nor a type alias can introduce a method on its target. -/
def indexMethods (src : FileExports) : FileExports := Id.run do
  if src.nominals.isEmpty then return src
  let mut inherent := src.inherent
  for (n,target) in src.procedures do
    if !n.contains '_' then continue
    let mut offset := 0
    for part in (n.splitOn "_").dropLast do
      offset := offset + part.length + 1
      let some id := src.nominals[n.take (offset-1)]? | continue
      inherent := inherent.insert id ((inherent.getD id {}).insert (n.drop offset) target)
  return {src with inherent}

/-- An input group uses the same authored name as a template but occupies
    its own slot under the internal `..` prefix. -/
def qualify (dest src : FileExports) (alias : String) : FileExports :=
  let add := fun (out members : Symbols) => members.fold (fun acc n target =>
    let key := if n.startsWith ".." then ".." ++ alias ++ "." ++ n.drop 2 else alias ++ "." ++ n
    acc.insert key target) out
  let protocols := src.protocols.fold (fun acc n methods => acc.insert (alias ++ "." ++ n) methods) dest.protocols
  {dest.update src add with protocols, inherent := dest.inherent.insertMany src.inherent}

def select (dest src : FileExports) (name local_ : String) : FileExports :=
  let copy := fun (key label : String) (out members : Symbols) =>
    match members[key]? with
    | none => out
    | some target => out.insert label target
  let dest := match src.nominals[name]? with
    | none => dest
    | some id => (src.inherent[id]?).elim dest fun methods =>
      {dest with inherent := dest.inherent.insert id methods}
  let add := copy name local_
  let out := dest.update src add (fun out members => copy (".." ++ name) (".." ++ local_) (add out members) members)
  let out := if !src.tables.contains name then out else
    let tables := src.tables.fold (fun acc column id =>
      if column.startsWith (name ++ ".") then acc.insert (local_ ++ column.drop name.length) id else acc) out.tables
    {out with tables}
  match src.protocols[name]? with
  | none => out
  | some members =>
    let procedures := members.foldl (fun keys m => copy (name ++ "_" ++ m) (local_ ++ "_" ++ m) keys src.procedures) out.procedures
    {out with procedures, protocols := out.protocols.insert local_ members}

end FileExports

abbrev ExportIndex := Std.HashMap String FileExports

structure Selection where
  source : String
  name : String
  local_ : String
  site : String
  deriving Inhabited

/-- Files of one manifest unit already publish each sibling's original name. -/
def Selection.sameMember (s : Selection) (owner : String) : Bool :=
  s.source == owner && s.name == s.local_

structure ImportScope where
  qualifiers : Symbols := {}
  selected : Array Selection := #[]
  deriving Inhabited

/-- Public edges carry individual names. Only re-exports of that same
    declaration need ordering, even in a cycle of file dependencies. -/
structure ImportPlan where
  scopes : Std.HashMap String ImportScope := {}
  forwarding : Array (String × Selection) := #[]
  deriving Inhabited

def ImportPlan.add (plan : ImportPlan) (file owner : String)
    (imports : Array (FileImport × String)) : Except String ImportPlan := do
  let mut scope : ImportScope := {}
  let mut forwarding := plan.forwarding
  let mut taken : Std.HashSet String := {}
  for (row,source) in imports do
    let some alias := row.alias | continue
    let site := s!"{file}:{row.line}"
    if scope.qualifiers[alias]?.any (· != source) then throw s!"{site}: duplicate import qualifier '{alias}'"
    scope := {scope with qualifiers := scope.qualifiers.insert alias source}
    for (name,local_) in row.selected do
      if taken.contains local_ then throw s!"{site}: duplicate import selection '{local_}'"
      taken := taken.insert local_
      let member : Selection := {source,name,local_,site}
      scope := {scope with selected := scope.selected.push member}
      if row.public_ && !member.sameMember owner then forwarding := forwarding.push (owner,member)
  return {scopes := plan.scopes.insert file scope,forwarding}

def ImportPlan.order (plan : ImportPlan) : Except String ImportPlan := do
  if plan.forwarding.isEmpty then return plan
  let mut keys : Std.HashMap (String × String) Nat := {}
  for ((owner,d),i) in plan.forwarding.zipIdx do
    let key := (owner,d.local_)
    if keys.contains key then throw s!"{d.site}: duplicate export '{d.local_}'"
    keys := keys.insert key i
  let graph := plan.forwarding.map fun (_,d) => keys[(d.source,d.name)]?.toList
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
def ImportPlan.publish (plan : ImportPlan) (units : ExportIndex) : ExportIndex :=
  plan.forwarding.foldl (fun index (owner,d) =>
    let dest := index.getD owner {}
    let src := index.getD d.source {}
    index.insert owner (dest.select src d.name d.local_)) units

def ImportScope.bind (scope : ImportScope) (units : ExportIndex) (initial : FileExports := {}) : FileExports :=
  let qualified := scope.qualifiers.fold (fun acc alias dep => acc.qualify (units.getD dep {}) alias) initial
  scope.selected.foldl (fun acc d => acc.select (units.getD d.source {}) d.name d.local_) qualified

def ImportScope.check (scope : ImportScope) (units : ExportIndex) (owner : String)
    (shared own : FileExports) : Except String Unit := do
  for d in scope.selected do
    unless (units.getD d.source {}).contains d.name do throw s!"{d.site}: '{d.source}' does not export '{d.name}'"
    if own.contains d.local_ || (shared.contains d.local_ && !d.sameMember owner) then
      throw s!"{d.site}: import selection '{d.local_}' conflicts with a local declaration"

end Vive.Source
