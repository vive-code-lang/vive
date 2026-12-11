-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.CommandSource
import Vive.Compiler.Native
import Vive.Compiler.Options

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

/-- Discovery follows the defining module identity after implementation selection.
    Native providers and generic signatures have no public host wrapper of their own. -/
private def ExportSelection.resolve (selection : ExportSelection) (root : String) (graph : Core.Checked) :
    Core.Result ExportPairs := do
  match selection with
  | .pairs entries => return entries
  | .publicRoots stem =>
    let entries := graph.procs.filterMap fun q =>
      let d := q.decl
      if d.origin == root && !d.isPrivate && d.params.isEmpty && !d.isMethod && d.nativeLeaf.isNone then
        some (d.name, stem ++ d.name.replace "." "_")
      else none
    if entries.isEmpty then throw s!"{root}: no public concrete procedures"
    return entries

/-- One admission shared by roots from the same file and grant set. -/
structure ExportGroup where
  entries : ExportPairs
  emit : Exporter
  root : String
  sources : Array String
  withInterface : Bool
  authoredNames : Std.HashMap String Surface.Frontend.AuthoredNames

def ExportGroup.prepare (path : String) (selection : ExportSelection) (flags : List String) (withInterface := false)
    (binding : Option Core.Native.BorrowedABI.Request := none) : IO ExportGroup := do
  let options ← readExportOptions flags
  let ⟨root,input⟩ ← CommandSource.capture path options.modules
  let graph ← IO.ofExcept (fromFiles input)
  let entries ← IO.ofExcept (selection.resolve input.texts.head!.1 graph)
  let symbols := entries.map Prod.snd
  options.validate symbols
  let emit ← IO.ofExcept (exporter graph symbols options.trusted options.valueRoots (← loopPolicy)
    options.optimizer options.workspaceRoots binding options.cBinding withInterface)
  if !withInterface then return ⟨entries, emit, path, #[], false, {}⟩
  let mut sources := input.sourcePaths ++ options.inputs
  if let some file ← IO.getEnv "VIVE_LOOP_PROFILE" then
    sources := sources.push (← absoluteInputPath file)
  let authored := input.surfaceModules.map fun _ m => m.authoredNames
  return ⟨entries, emit, ← absoluteInputPath root.toString, sources, true, authored⟩

/-- Retain just the interface after a translation unit reaches its provisional file. -/
structure ExportNames where
  symbol : String
  providers : List (String × Core.Native.Provider) := []
  frameRuntime : Bool := false
  usesIeeeRuntime : Bool := false
  metadata : Option Lean.Json := none
  providerObjects : List String := []

def ExportNames.ofExport (u : C.Export) : ExportNames where
  symbol := u.symbol
  providers := u.providers
  frameRuntime := u.runtime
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
  let workers := if group.authoredNames.isEmpty then u.workers else u.workers.map fun w =>
    match group.authoredNames[w.source]?.bind (·[w.procedure]?) with
    | some (file,name) => {w with source := file, procedure := name}
    | none => w
  let metadata := Json.mkObj [
    ("root", toJson group.root), ("procedure", toJson proc), ("symbol", toJson u.symbol),
    ("declaration", toJson u.declaration), ("placement", toJson mode), ("inlineRequested", toJson requested),
    ("workers", toJson workers), ("providers", toJson providers), ("files", toJson files),
    ("runtime", toJson u.runtime)]
  return { names with metadata := some metadata }

open Lean (Json toJson) in
def writeInterface (path : Option String) (inputs : Array String) (units : List ExportNames) : IO Unit := do
  let some path := path | return
  let mut seen : Std.HashSet String := {}
  let mut sources := #[]
  for input in inputs do
    unless seen.contains input do
      seen := seen.insert input
      sources := sources.push input
  let metadata := Json.mkObj [
    ("sources", toJson sources), ("exports", toJson (units.filterMap (·.metadata)))]
  IO.FS.writeFile path (metadata.compress ++ "\n")

end Vive.Compiler
