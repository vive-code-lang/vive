-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Surface.CheckedIndex
import Vive.Surface.Frontend
import Vive.Surface.Export
import Vive.Surface.Provider.Load
import Vive.Surface.Provider.Json
import Vive.Surface.ModuleGraph.Providers

namespace Vive.Surface
open _root_.System

/-- Standalone exports import the same provider roots that supplied the checked signatures. -/
structure Program extends Frontend where
  providerFiles : List FilePath := []
  /-- Paths watched by the editor, including transitive imports and their aliases. -/
  providerPaths : Array String := #[]
  deriving Inhabited

namespace Program

structure LoadOptions extends Frontend.Options where
  providers : List FilePath := []
  providerInterface : Option Lean.Json := none
  /-- Only editor checks read open buffers in place of provider files. -/
  providerBuffers : Std.HashMap String String := {}
  source : Option String := none
  files : Std.HashMap String String := {}

private def LoadOptions.providerFiles (options : LoadOptions) (graph : ModuleGraph) : IO (List FilePath) := do
  unless options.providers.isEmpty do
    let dir ← IO.currentDir
    return ← options.providers.mapM fun file => do return dir / (← ModuleGraph.entryPath file options.providerBuffers)
  if options.providerInterface.isSome then return []
  return (← ModuleGraph.libraries).providers graph

private def LoadOptions.catalog (options : LoadOptions) (graph : ModuleGraph) (roots : List FilePath)
    (session? : Option Core.Declarations.Session) : IO (Option Provider.Catalog × Array String) := do
  match options.providerInterface, roots with
  | some api,_ =>
    let entry := graph.modules[0]!
    let c ← IO.ofExcept ((Provider.Catalog.ofJson api).mapError fun msg =>
      s!"{entry.label}:{entry.parsed.name.line}:{entry.parsed.name.column}: S_LIBRARY: {msg}")
    return (some c,#[])
  | _,file :: rest =>
    let (c,files) ← Provider.Catalog.capture file rest session? options.providerBuffers.toList
    return (some c,files.sourcePaths)
  | _,[] => return (none,#[])

/-- Admit a frozen module graph, including the exact topology restored by authoring tools. -/
def ofGraph (graph : ModuleGraph) (options : LoadOptions := {})
    (session? : Option Core.Declarations.Session := none) : IO Program := do
  let providerFiles ← options.providerFiles graph
  let (provider,providerPaths) ← options.catalog graph providerFiles session?
  let frontend ← IO.ofExcept (Frontend.admit graph provider options.toOptions)
  unless ← graph.unchanged do
    let entry := graph.modules[0]!
    return ← IO.ofExcept (failAt entry.label entry.parsed.name.toSite "S_STALE" "module source changed during checking")
  return {toFrontend := frontend, providerFiles, providerPaths}

def loadWith (path : FilePath) (options : LoadOptions := {}) (entryRead : Option String := none)
    (session? : Option Core.Declarations.Session := none) : IO Program := do
  let standalone := (options.features.getObjValAs? Bool "isolated_failure_scopes").toOption.getD false
  ofGraph (← ModuleGraph.load path options.source options.files standalone entryRead) options session?

def load (path : FilePath) (provider : Option FilePath := none) :=
  loadWith path {providers := provider.toList}

abbrev relativeImport := Source.relativeImport

/-- Effective checked bodies after applying the selected terminal-sharing plan. -/
def exportFunctions (p : Program) : Array CheckedFunction :=
  match p.terminalTails with
  | some plan => p.checked.functions.map plan.apply
  | none => p.checked.functions

/-- Follow calls whose targets have rows in the checked table. -/
def exportCallees (functions : FunctionIndex) (name : String) : Except String (List String) := do
  let some f := functions[name]? | throw s!"unknown Surface entry {name}"
  return f.calls.toList.filter functions.contains

/-- Names and layouts assigned before inlining. The physical export pass
    numbers the retained frames separately. -/
structure Bindings extends Export.Symbols.Table where
  layouts : Std.HashMap String ProcedureLayout := {}
  authored : Std.HashSet String := {}

/-- Keep valid, unoccupied authored identifiers. A generated spelling must
    also avoid checked names that appear later in declaration order. -/
def Bindings.assign (env : TypeEnv) (functions : FunctionIndex) (reachable : Std.HashSet String)
    (b : Bindings) (f : CheckedFunction) : Bindings :=
  let name := f.decl.name.text
  if !reachable.contains name then b else
    -- Release the old table before insertion so Lean can reuse each map.
    let ⟨⟨names,occupied,serial⟩,layouts,authored⟩ := b
    let chosen :=
      if Identifier.valid name && !occupied.contains name then (serial,name)
      else
        let (i,fresh) := NameSupply.first (fun n => occupied.contains n || functions.contains n)
          "surface_local_" serial
        (i+1,fresh)
    let symbol := chosen.2
    let hasBody := f.decl.value matches .function {body := .statements _,..} | .function {body := .framed ..,..}
    { names := names.insert name symbol
      occupied := occupied.insert symbol
      serial := chosen.1
      layouts := layouts.insert name (defaultLayout env f symbol true)
      authored := if hasBody then authored.insert symbol else authored }

/-- Admit every declaration once in the program pipeline. A request lowers the union
    of the selected roots and their dependencies once, including any generated workers.
    Each independent export can then plan and render its own reachable Core frames. -/
def exportInputs (p : Program) (entries : Array String) (outputDir : Option FilePath := none) :
    Except String Export.Input := do
  let checked := p.exportFunctions
  let functions := checkedIndex checked
  let reachable ← Analysis.Reachable.extendFromRoots entries.toList (exportCallees functions) {}
  let reserved := (p.provider.map fun c => Std.HashSet.ofList c.procedures.keys).getD {}
  let bindings := checked.foldl (Bindings.assign p.checked.types functions reachable)
    {names := {},occupied := reserved,serial := 0}
  let root := p.graph.modules[0]!
  let mut declarations := #[]
  let mut calls : CallPlan.Calls := {}
  let mut entryChecks := {}
  let mut preamble := #[]
  let mut imported : Std.HashSet String := {}
  unless p.providers.isEmpty && p.checked.types.hosts.isEmpty do
    for file in p.providerFiles do
      preamble := preamble.push {header := {number := 1,content := ["import",outputDir.elim file.toString (relativeImport file)],file := some root.label}}
      imported := reserved
  preamble := preamble ++ Ownership.declarations p.checked.types
  let mut helpers : GeneratedHelpers := {}
  for f in checked do
    let some layout := bindings.layouts[f.decl.name.text]? | continue
    unless bindings.authored.contains layout.name do continue
    calls := calls.insert layout.name ((CallPlan.occurrences f).map fun n => bindings.names.getD n n)
    let group ← compileProcedure f.path p.checked.types f layout bindings.layouts p.providers (some bindings.occupied) (p.operandTemps f.decl.name.text)
    if group.entryChecks.start < group.entryChecks.stop then
      entryChecks := entryChecks.insert layout.name group.entryChecks
    let (seen,bodies) := helpers.collect group.declarations
    helpers := seen
    for d in bodies do
      if d.procedure.isSome then declarations := declarations.push d
      else preamble := preamble.push d
  return Export.Input.prepare {
    entry := (entries[0]?.bind fun n => bindings.names[n]?).getD ""
    procedures := declarations
    symbols := bindings.names, preamble, reserved, imported, calls, entryChecks
    authored := some bindings.authored
    sourceFiles := p.graph.modules.size > 1 || p.failureScopes.marked
    path := root.label
  }

def exportInput (p : Program) (entry : String) (outputDir : Option FilePath := none) :=
  p.exportInputs #[entry] outputDir

end Program
end Vive.Surface
