-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

/-- Admit every declaration once in the program pipeline. A request lowers the union
    of the selected roots and their dependencies once, including any generated workers.
    Each independent export can then plan and render its own reachable Core frames. -/
def exportInputs (p : Program) (entries : Array String) (outputDir : Option FilePath := none) :
    Except String Export.Input := do
  let checked := match p.terminalTails with
    | some plan => p.checked.functions.map plan.apply
    | none => p.checked.functions
  let functions := Std.HashMap.ofList (checked.toList.map fun f => (f.decl.name.text,f))
  let mut reachable : Std.HashSet String := {}
  let mut pending := entries.toList
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if reachable.contains name then continue
    let some f := functions[name]? | throw s!"unknown Surface entry {name}"
    reachable := reachable.insert name
    for n in f.calls do
      if functions.contains n then pending := n :: pending
  let reserved := (p.provider.map fun c => Std.HashSet.ofList c.procedures.keys).getD {}
  -- Keep authored Core identifiers when available. Linked Source identities (e.g.
  -- library.member) receive unit-local spellings independently of the selected root.
  let mut occupied := reserved
  let mut symbols : Std.HashMap String String := {}
  let mut layouts : Std.HashMap String ProcedureLayout := {}
  let mut authored : Std.HashSet String := {}
  let mut serial := 0
  for f in checked do
    unless reachable.contains f.decl.name.text do continue
    let name := f.decl.name.text
    let mut symbol := name
    if !Identifier.valid name || occupied.contains name then
      let (i,fresh) := NameSupply.first (fun n => occupied.contains n || functions.contains n)
        "surface_local_" serial
      symbol := fresh
      serial := i+1
    occupied := occupied.insert symbol
    symbols := symbols.insert name symbol
    layouts := layouts.insert name (defaultLayout p.checked.types f symbol true)
    if f.decl.value matches .function {body := .statements _,..} | .function {body := .framed ..,..} then authored := authored.insert symbol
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
    let some layout := layouts[f.decl.name.text]? | continue
    unless authored.contains layout.name do continue
    calls := calls.insert layout.name ((CallPlan.occurrences f).map fun n => symbols.getD n n)
    let group ← compileProcedure f.path p.checked.types f layout layouts p.providers (some occupied) (p.operandTemps f.decl.name.text)
    if group.entryChecks.start < group.entryChecks.stop then
      entryChecks := entryChecks.insert layout.name group.entryChecks
    let (seen,bodies) := helpers.collect group.declarations
    helpers := seen
    for d in bodies do
      if d.procedure.isSome then declarations := declarations.push d
      else preamble := preamble.push d
  return Export.Input.prepare {
    entry := (entries[0]?.bind fun n => symbols[n]?).getD ""
    procedures := declarations
    symbols, preamble, reserved, imported, calls, entryChecks
    authored := some authored
    sourceFiles := p.graph.modules.size > 1 || p.failureScopes.marked
    path := root.label
  }

def exportInput (p : Program) (entry : String) (outputDir : Option FilePath := none) :=
  p.exportInputs #[entry] outputDir

end Program
end Vive.Surface
