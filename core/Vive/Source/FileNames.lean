-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Paths
import Vive.Source.PathLiteral
import Vive.Source.Procedure
import Vive.Source.Comments
import Vive.Source.Targets
import Vive.Std.Manifest
import Vive.Surface.Frame.CallScope.Index

namespace Vive.Source

inductive ImportKind where
  | plain | publish | provider
  deriving BEq, DecidableEq

structure FileImport where
  name : String
  alias : Option String
  line : Nat
  kind : ImportKind := .plain

def FileImport.public_ (d : FileImport) := d.kind == .publish

def FileImport.parse? (line : Nat) : List String → Option FileImport
  | ["import",name,"as",alias] => some ⟨name,some alias,line,.plain⟩
  | ["import",name] =>
    if FileImport.isPath name then some ⟨name,none,line,.plain⟩ else
      let parts := name.splitOn "."
      if !Vive.Std.Library.all.any (·.name == name) && parts.all (Identifier.valid · true) then
        some ⟨name,some parts.getLast!,line,.plain⟩
      else none
  | _ => none

/-- Expand a group to the same paths as individual file imports. -/
def FileImport.group? (line : Nat) (kind : ImportKind) (names : List String) : Option (Array FileImport) :=
  if !names.isEmpty && names.all (fun n => Identifier.valid n true || FileImport.isPath n) then
    some (names.toArray.map fun n =>
      let path := PathLiteral.fileName n
      ⟨path,none,line,kind⟩)
  else none

/-- Discovery and declaration lowering agree on the files in a source row.
    Each dependency keeps its defining path when the caller re-exports it. -/
def fileGroup? (r : Rows.Row) : Option (Array FileImport) := do
  match ← (PathLiteral.read (lineTokens r.slice)).toOption with
  | "imports" :: names => FileImport.group? r.number .plain names
  | "providers" :: names => FileImport.group? r.number .provider names
  | "pub" :: "imports" :: names => FileImport.group? r.number .publish names
  | ["pub","import",name] =>
    if FileImport.isPath name then some #[⟨name,none,r.number,.publish⟩] else none
  | _ => none

def FileImport.fromRow (r : Rows.Row) : Option FileImport := do
  if (r.slice.trimLeft.dropPrefix? "import".toSubstring).isSome then
    FileImport.parse? r.number (← (PathLiteral.read (lineTokens r.slice)).toOption)
  else none

def FileImport.batch? (r : Rows.Row) : Option (Array FileImport) :=
  let group := if fileGroupDirective r.slice then fileGroup? r else none
  group <|> (FileImport.fromRow r).map (fun dep => #[dep])

@[inline] def FileImport.append (out : Array FileImport) (row : Rows.Row) :=
  match FileImport.batch? row with
  | none => out
  | some ds => out ++ ds

/-- Import order is preserved in snapshots, including through file aliases. -/
def fileImports (source : String) (unit : Option Module) : Array FileImport :=
  match unit with
  | some m => m.declarations.filterMap fun d => FileImport.parse? d.header.number d.words
  | none => Rows.foldVisible source FileImport.append #[]

/-- Capture prepends resolved paths. Pair each authored import with the
    file the loader chose, preserving repeated imports and their order. -/
def importBindings (rows : Array α) (edges : List String) : Array (α × String) :=
  rows.zip edges.reverse.toArray

/-- Files have lexical names even outside a package. A named import presents
    only its public procedure contracts. Type identity is independent of the
    caller's choice of qualifier. -/
structure FileNames where
  imports : Std.HashMap String String := {}
  procedures : Std.HashMap String String := {}
  privateSites : List (String × Line) := []
  types : Surface.Frame.TypeNames := {}
  opened : Std.HashMap String Surface.Frame.FileProcedure := {}
  deriving Inhabited

namespace FileNames

def modulePrefix (mod : String) := "module_" ++ Identifier.component mod ++ "_"

/-- A value can share a spelling with a Core provider. In its own
    module, calls use the fresh worker symbol. Importers see the
    authored name and resolve to that same worker. -/
def ofModule (unit : Module) (qualifier : String) : FileNames × FileNames := Id.run do
  let mut names : FileNames := {}
  let mut renamed := #[]
  for d in unit.declarations do
    if let some name := Surface.Frame.TypeNames.declared? d then
      names := {names with types := names.types.insert name (qualifier ++ name)}
    if let some p := d.procedure then
      let n := Targets.name p.name
      if d.isPrivate then names := {names with privateSites := (n,d.header) :: names.privateSites}
      else
        let symbol := qualifier ++ n
        names := {names with procedures := names.procedures.insert n symbol}
        if let some source := d.sourceName? then renamed := renamed.push (n,source,symbol)
  let procedures := renamed.foldl (fun visible (n,source,symbol) =>
    (visible.erase n).insert source symbol) names.procedures
  return (names,{names with procedures})

def includeAs (names other : FileNames) (alias : String) : FileNames :=
  let add := fun (source dest : Std.HashMap String String) =>
    source.fold (fun env n symbol => env.insert (alias ++ n) symbol) dest
  -- The shared call index already retains unqualified private sites.
  let privateSites := if alias.isEmpty then names.privateSites else
    other.privateSites.foldl (fun sites (n,site) => (alias ++ n,site) :: sites) names.privateSites
  {names with
    privateSites
    procedures := add other.procedures names.procedures
    types := add other.types.bindings names.types.bindings}

/-- As with open prefixes, a short type needs one provider and no exact
    meaning. Drop conflicts so an explicit selection can still bind them. -/
def openTypes (names : FileNames) (sources : List Surface.Frame.TypeBindings)
    (exact : Std.HashSet String) : FileNames := Id.run do
  let mut bindings := names.types.bindings
  let mut taken := exact
  for source in sources do
    for (n,target) in source do
      if taken.contains n then continue
      if bindings[n]?.any (· != target) then
        taken := taken.insert n
        bindings := bindings.erase n
      else bindings := bindings.insert n target
  return {names with types := bindings}

/-- A local procedure takes precedence over a name inherited from a
    file path, including a formerly ambiguous one. -/
def shadow (names : FileNames) (key : String) : FileNames :=
  {names with opened := names.opened.erase key}

/-- Opening a module affects calls but never renames a local declaration. -/
def declarationSymbol (names : FileNames) (n : String) := names.procedures.getD n n

def symbol (names : FileNames) (n : String) :=
  (names.procedures[n]? <|> names.opened[n]?.bind (·.symbol?)).getD n

/-- The header pass can expand local procedure declarations. Resolve
    short names against those declarations at the same point as calls. -/
def inModule (names : FileNames) (unit : Module) : FileNames :=
  if names.opened.isEmpty then names else
    unit.declarations.foldl (fun ns d =>
      match d.procedure with
      | none => ns
      | some p => ns.shadow (Targets.name p.name)) names

private def bindAlias (s calls : Surface.Frame.Callables) (n sym : String) :=
  match s.shared[sym]? with
  | none => calls
  | some c => {calls with shared := calls.shared.insert n c, members := calls.members.add n c}

def calls (names : FileNames) (s : Surface.Frame.Callables) : Surface.Frame.Callables :=
  let bind := bindAlias s
  let scope := {s with nominals := names.types, hidden := s.hidden.insertMany names.privateSites}
  -- Plain files already publish short names in the shared index. A typed
  -- provider cannot silently replace a visible procedure from one of them.
  let opened := names.opened.fold (fun (calls : Surface.Frame.Callables) n p =>
    match p with
    | .member owner sym =>
      match (s.find? n).bind (·.modulePath) with
      | none => bind calls n sym
      | some other =>
        let conflict := Surface.Frame.FileProcedure.ambiguous owner other
        let fileScope := calls.fileScope.map fun scope => {scope with opened := scope.opened.insert n conflict}
        {calls with fileScope, shared := calls.shared.erase n}
    | .ambiguous .. => {calls with shared := calls.shared.erase n}) scope
  names.procedures.fold bind opened

/-- Named imports can look up a member through the local aliases without
    copying the shared index. Open imports can also hide ambiguous names. -/
def interfaces (names : FileNames) (s : Surface.Frame.Callables) : String → Option Surface.Frame.Callable :=
  if !names.opened.isEmpty then (names.calls s).firstMember? else
  let aliases := names.procedures.fold (bindAlias s) {}
  fun name => aliases.firstMember? name <|> s.firstMember? name

def link (names : FileNames) (unit : Module) : Module := Id.run do
  let scope := names.inModule unit
  let rename := fun (l : Line) =>
    {l with content := Id.run (Targets.mapInstruction l.content (pure ∘ scope.symbol))}
  let declarations := unit.declarations.map fun d => Id.run do
    if let some alias := (FileImport.parse? d.header.number d.words).bind (·.alias) then
      return {d with header := {d.header with content := ["import",names.imports[alias]!]}}
    let body := d.body.map rename
    if let some p := d.procedure then
      let n := Targets.name p.name
      let target := names.declarationSymbol n
      if n == target || d.isPrivate then return {d with body}
      return {d.renameProcedure (target ++ p.name.drop n.length) with body, sourceName? := some (d.sourceName?.getD n)}
    return {d with header := rename d.header,body}
  return {unit with declarations}

end FileNames

end Vive.Source
