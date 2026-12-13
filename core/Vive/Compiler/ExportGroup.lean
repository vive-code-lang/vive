-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Compiler.CommandSource
import Vive.Compiler.Entries
import Vive.Compiler.Native
import Vive.Compiler.Options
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
private def rustLabels (names : Source.Symbols) : Source.Symbols := Id.run do
  let mut labels : Source.Symbols := {}
  for (name,key) in names do
    if let some prev := labels[key]? then
      if prev.contains '.' == name.contains '.' then
        if prev < name then continue
      else if name.contains '.' then continue
    labels := labels.insert key name
  return labels

private def hostProjections (files : Source.Files) (graph : Core.Checked)
    (rust : Option Core.Native.BorrowedABI.Projection) (c : Option HostView.C.Binding) :
    Core.HostProjections × (String → String → String) :=
  let root := files.texts.head!.1
  let names := (files.names.getD root {}).nominals
  let published := Thunk.mk fun _ => rustLabels names
  let declared origin := if origin == root then {} else (files.names.getD origin {}).nominals
  -- A function-only reexport still uses types in the worker's defining file.
  let label origin :=
    let labels := published.get
    let localNames := rustLabels (declared origin)
    let hidden := Thunk.mk fun _ => files.hiddenTypeNames origin
    fun key =>
      match labels[key]?, localNames[key]? with
      | some name, _ => name
      | none, some name => if names.contains name then "::" ++ name else name
      | none, none => hidden.get.getD key key
  if rust.isNone && c.isNone then (fun _ => pure (none,none),label) else
  let project : Core.HostProjections := fun origin => do
    let aliases := Source.FileExports.overlay (declared origin) names
    let host ← c.mapM (·.resolve aliases)
    let some req := rust | return (none,host)
    let members := req.members.map fun m => {m with record := aliases.getD m.record m.record}
    return (some {req with members, label := label origin},host)
  let direct := project root
  let select : Core.HostProjections := fun key => do
    let origin := (← graph.procedure key).decl.origin
    if origin == root then direct else project origin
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
  providerObjects : List String

def ExportNames.ofExport (u : C.Export) : ExportNames where
  symbol := u.symbol
  providers := u.providers
  usesIeeeRuntime := u.usesIeeeRuntime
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
