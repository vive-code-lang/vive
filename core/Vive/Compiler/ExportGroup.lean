-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Compiler.CommandSource
import Vive.Compiler.Entries
import Vive.Compiler.Native
import Vive.Compiler.Options
import Vive.Core.DeferredIndex
import Vive.Source.Module.TypeNames

namespace Vive.Compiler

abbrev ExportPairs := List (String × String)

inductive ExportSelection where
  | pairs (entries : ExportPairs)
  | publicRoots (stem : String)

private def exportPairs : List String → Core.Result ExportPairs
  | [] => pure []
  | proc :: symbol :: rest => return (proc, symbol) :: (← exportPairs rest)
  | _ => throw "expected a procedure and a C symbol for each export"

def ExportSelection.parse : List String → Core.Result (ExportSelection × List String)
  | "--public-prefix" :: stem :: flags => return (.publicRoots stem,flags)
  | ["--public-prefix"] => throw "expected a symbol prefix after --public-prefix"
  | args => do
    let (entries, flags) := args.span (!·.startsWith "--")
    if entries.isEmpty then throw "expected at least one export"
    return (.pairs (← exportPairs entries),flags)

/-- Keep public spellings in the manifest even when several names select one worker. -/
private def ExportSelection.resolve (selection : ExportSelection) (root : String)
    (input : Source.Files) (graph : Core.Checked) :
    Core.Result ExportPairs := do
  match selection with
  | .pairs entries => return entries
  | .publicRoots stem =>
    let labels := Entries.labelsIn input root
    let entries := graph.procs.flatMap fun q =>
      let d := q.decl
      if d.params.isEmpty && !d.isMethod && d.nativeLeaf.isNone then
        (Entries.publicNames labels q).map fun name => (name, stem ++ name.replace "." "_")
      else []
    if entries.isEmpty then throw s!"{root}: no public concrete procedures"
    return entries

/-- One admission shared by roots from the same file and grant set. -/
structure ExportGroup where
  entries : ExportPairs
  emit : Exporter
  root : String
  sources : Array String
  withInterface : Bool
  label : String → String → String

/-- Prefer an unqualified import for Rust, breaking ties in lexical order. -/
private def rustLabels (names : Source.Symbols) : Source.Symbols :=
  names.fold (init := ({} : Source.Symbols)) fun labels name key =>
    labels.alter key fun old => some <| old.elim name fun prev =>
      if prev.contains '.' == name.contains '.' then
        if prev < name then prev else name
      else if name.contains '.' then prev else name

/-- Workers in a batch can share one imported scope, even across reexports. -/
private def byOrigin (files : Source.Files) (read : String → α) : Analysis.NameIndex α :=
  let scopes := files.names.map fun file _ => Thunk.mk fun _ => read file
  ⟨fun file => match scopes[file]? with
    | some cell => cell.get
    | none => read file⟩

/-- Type labels and projection names in a worker's scope before Rust escaping. -/
structure HostNames where
  label : String → String
  resolve : String → String

/-- A saved re-export retains the projecting file's scope. Forwarding is
    ordered from providers to callers. Workers from one origin share the
    intermediate scopes common to their public routes. -/
private def hostRoutes (files : Source.Files) (root : String) : Std.HashMap String (List String) := Id.run do
  let mut paths : Std.HashMap (String × String) (String × List String) := {}
  let mut routes : Std.HashMap String (List String) := {}
  for (file,s) in files.importPlan.forwarding do
    unless (files.names[file]?).any (fun names => names.procedures.contains s.local_) do continue
    let (origin,parents) := paths.getD (s.source,s.name) (s.source,[])
    if file == root then
      routes := routes.alter origin fun old => some <| old.elim parents (·.filter parents.contains)
    else paths := paths.insert (file,s.local_) (origin,file::parents)
  return routes

def hostNames (files : Source.Files) (c : Option HostView.C.Binding := none)
    (rust : Option Core.Native.BorrowedABI.Projection := none) : Analysis.NameIndex HostNames :=
  let members := Core.deferredIndex fun _ =>
    rust.elim {} fun p => Std.HashSet.ofList (p.members.map (·.record))
  let projected name :=
    c.any (fun b => b.types.contains name || b.fields.contains name || b.owners.contains name) ||
    members.get.contains name
  let root := files.texts.head!.1
  let declared file := (files.names.getD file {}).nominals
  let facade := files.names.getD root {}
  let names := facade.nominals
  let publicNames := Core.deferredIndex fun _ => rustLabels names
  let routes := Core.deferredIndex fun _ => hostRoutes files root
  byOrigin files fun origin =>
    let parents := if origin == root then [] else
      (routes.get.getD origin []).map fun file =>
        let scope := files.names.getD file {}
        (scope,Core.deferredIndex fun _ => rustLabels scope.nominals)
    let local_ := declared origin
    -- A private facade declaration matters to an imported worker only if
    -- the projection explicitly distinguishes the pair with ::name.
    let outerKey? (scope : Source.FileNames) name := do
      let key ← scope.nominals[name]?
      guard (origin == root || !scope.own.nominals.contains name ||
        scope.published.nominals.contains name || projected ("::" ++ name))
      return key
    let rootKey? name := outerKey? facade name <|> parents.findSome? (fun p => outerKey? p.1 name)
    let preferred := if origin == root then publicNames else Core.deferredIndex fun _ => rustLabels local_
    let hidden := Core.deferredIndex fun _ => files.hiddenTypeNames origin
    let label key :=
      let outer := publicNames.get[key]? <|> parents.findSome? (fun p => p.2.get[key]?)
      let name := match outer with
        | some name =>
          if name.contains '.' && !projected name then
            -- Importing a worker can also expose a qualified name for its
            -- public types. Keep an unambiguous short name from its issuer.
            let short (labels : Thunk Source.Symbols) := (labels.get[key]?).filter fun n =>
              !n.contains '.' && (!(rootKey? n).any (· != key) || projected ("::" ++ n))
            (parents.findSome? (fun p => short p.2) <|> short preferred).getD name
          else name
        | none => match preferred.get[key]? with
          | some name => name
          | none => hidden.get.getD key key
      if (rootKey? name).any (· != key) then "::" ++ name else name
    -- Only a mapping outside both lexical scopes needs the reverse index.
    let nested := Core.deferredIndex fun _ => hidden.get.fold (init := ({} : Source.Symbols))
      fun table key _ => table.insert (label key) key
    let resolve name :=
      if let some key := rootKey? name then key else
      if let some key := local_[name]? then key else nested.get.getD name name
    ⟨label,resolve⟩

private def hostProjections (files : Source.Files) (graph : Core.Checked)
    (rust : Option Core.Native.BorrowedABI.Projection) (c : Option HostView.C.Binding) :
    Core.HostProjections × (String → String → String) :=
  let scopes := hostNames files c rust
  let label origin := (scopes.get origin).label
  if rust.isNone && c.isNone then (fun _ => pure (none,none),label) else
  let project : Core.HostProjections := fun origin => do
    let scope := scopes.get origin
    let host ← c.mapM (·.resolve scope.resolve)
    let some req := rust | return (none,host)
    let members := req.members.map fun m => {m with record := scope.resolve m.record}
    return (some {req with members, label := scope.label},host)
  let projections := byOrigin files project
  let select : Core.HostProjections := fun key => do projections.get (← graph.procedure key).decl.origin
  (select,label)

def ExportGroup.prepare (path : String) (selection : ExportSelection) (flags : List String) (withInterface := false)
    (binding : Option Core.Native.BorrowedABI.Projection := none) : IO ExportGroup := do
  let options ← readExportOptions flags
  let ⟨root,input⟩ ← CommandSource.capture path options.modules
  let graph ← checkFiles input
  let file := input.texts.head!.1
  let members := Entries.published input file
  let entries ← IO.ofExcept (selection.resolve file input graph)
  let symbols := entries.map Prod.snd
  options.validate symbols
  let (project,label) := hostProjections input graph binding options.cBinding
  let emit ← IO.ofExcept (exporter graph symbols options.trusted options.valueRoots (← loopPolicy)
    options.optimizer options.workspaceRoots project withInterface)
  let emit : Exporter := fun name symbol placement => do
    (emit (← Entries.inFile graph file name members) symbol placement).mapError (Diagnostic.file input)
  if !withInterface then return ⟨entries, emit, path, #[], false, label⟩
  let mut sources := input.sourcePaths ++ options.inputs
  if let some file ← IO.getEnv "VIVE_LOOP_PROFILE" then
    sources := sources.push (← absoluteInputPath file)
  return ⟨entries, emit, ← absoluteInputPath root.toString, sources, true, label⟩

/-- Retain just the interface after a translation unit reaches its provisional file. -/
structure ExportNames where
  symbol : String
  providers : List (String × Core.Native.Provider)
  usesIeeeRuntime : Bool
  metadata : Option Lean.Json := none
  carrierSymbols : Thunk (List String)
  providerObjects : List String

def ExportNames.ofExport (u : C.Export) : ExportNames where
  symbol := u.symbol
  providers := u.providers
  usesIeeeRuntime := u.usesIeeeRuntime
  carrierSymbols := u.carrierSymbols
  providerObjects := u.providerObjects

open Lean (Json toJson) in
def ExportGroup.describe (group : ExportGroup) (proc : String) (u : C.Export)
    (placement : C.Placement) (files : List String := []) : ExportNames := Id.run do
  let names := ExportNames.ofExport u
  if !group.withInterface then return names
  let (mode, requested) := match placement with
    | .external => ("external", false)
    | .embedded inlineRoot => ("embedded", inlineRoot)
  let providers := u.providers.map fun (symbol, params) => Json.mkObj [
    ("symbol", toJson symbol), ("declaration", toJson (Core.Native.foreignDeclaration symbol params))]
  let metadata := Json.mkObj [
    ("root", toJson group.root), ("procedure", toJson proc), ("symbol", toJson u.symbol),
    ("declaration", toJson u.declaration), ("placement", toJson mode), ("inlineRequested", toJson requested),
    ("workers", toJson u.workers), ("providers", toJson providers), ("files", toJson files),
    ("runtime", toJson u.runtime)]
  return { names with metadata := some metadata }

open Lean (Json toJson) in
def writeInterface (path : Option String) (inputs : Array String) (units : List ExportNames) : IO Unit := do
  let some path := path | return
  let sources := Analysis.unique inputs.toList
  let metadata := Json.mkObj [
    ("sources", toJson sources), ("exports", toJson (units.filterMap (·.metadata)))]
  IO.FS.writeFile path (metadata.compress ++ "\n")

end Vive.Compiler
