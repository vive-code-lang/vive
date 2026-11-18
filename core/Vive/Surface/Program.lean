-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Export
import Vive.Surface.Provider.Load
import Vive.Surface.Provider.Json

namespace Vive.Surface
open _root_.System

/-- A standalone compilation records the path of its provider for emitted Core imports. -/
structure Program extends Frontend where
  providerFile : Option FilePath := none
  deriving Inhabited

namespace Program

structure LoadOptions extends Frontend.Options where
  provider : Option FilePath := none
  providerInterface : Option Lean.Json := none
  source : Option String := none
  files : Std.HashMap String String := {}

/-- Admit a frozen module graph, including the exact topology restored by authoring tools. -/
def ofGraph (graph : ModuleGraph) (options : LoadOptions := {}) : IO Program := do
  let providerFile <- options.provider.mapM fun file => do
    if file.isAbsolute then return file
    return (<- IO.currentDir) / file
  let provider ← match options.providerInterface, options.provider with
    | some api,_ =>
      let entry := graph.modules[0]!
      some <$> IO.ofExcept ((Provider.Catalog.ofJson api).mapError fun msg =>
        s!"{entry.label}:{entry.parsed.name.line}:{entry.parsed.name.column}: S_LIBRARY: {msg}")
    | _,some file => some <$> Provider.Catalog.load file
    | _,_ => pure none
  let frontend ← IO.ofExcept (Frontend.admit graph provider options.toOptions)
  unless ← graph.unchanged do
    let entry := graph.modules[0]!
    return ← IO.ofExcept (failAt entry.label entry.parsed.name.toSite "S_STALE" "module source changed during checking")
  return {toFrontend := frontend, providerFile}

def loadWith (path : FilePath) (options : LoadOptions := {}) (entryRead : Option String := none) : IO Program := do
  let standalone := (options.features.getObjValAs? Bool "isolated_failure_scopes").toOption.getD false
  ofGraph (← ModuleGraph.load path options.source options.files standalone entryRead) options

def load (path : FilePath) (provider : Option FilePath := none) := loadWith path {provider}

/-- An emitted Core import resolves from the output directory, including for CLI
    typed units and ordinary procedure exports. -/
def relativeImport (path dir : FilePath) : String := Id.run do
  let mut origin := dir.components
  let mut target := path.components
  while !origin.isEmpty && !target.isEmpty && origin.head! == target.head! do
    origin := origin.tail!
    target := target.tail!
  return (mkFilePath (List.replicate origin.length ".." ++ target)).toString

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
  let reserved := (p.provider.map fun c => Std.HashSet.ofList (c.procedures.toList.map (·.1))).getD {}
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
      repeat
        symbol := s!"surface_local_{serial}"
        serial := serial+1
        unless occupied.contains symbol || functions.contains symbol do break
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
  if let some file := p.providerFile.filter (fun _ => !p.providers.isEmpty || !p.checked.types.hosts.isEmpty) then
    preamble := preamble.push {header := {number := 1,content := ["import",outputDir.elim file.toString (relativeImport file)],file := some root.label}}
    imported := reserved
  preamble := preamble ++ Ownership.declarations p.checked.types
  let mut helpers : Std.HashSet String := {}
  for f in checked do
    let some layout := layouts[f.decl.name.text]? | continue
    unless authored.contains layout.name do continue
    calls := calls.insert layout.name ((CallPlan.occurrences f).map fun n => symbols.getD n n)
    let group ← compileProcedure f.path p.checked.types f layout layouts p.providers (some occupied) (p.operandTemps f.decl.name.text)
    if group.entryChecks.start < group.entryChecks.stop then
      entryChecks := entryChecks.insert layout.name group.entryChecks
    for d in group.declarations do
      if let some proc := d.procedure then
        -- Different callers can request the same generated adapter.
        if !authored.contains proc.name then
          if helpers.contains proc.name then continue
          helpers := helpers.insert proc.name
        declarations := declarations.push d
      else preamble := preamble.push d
  let t := p.checked.types
  let copyable := fun ty => t.isScalar ty || t.isRecord ty || t.isOutcome ty
  let mut autoExclusions := #[]
  if p.provider.isSome then autoExclusions := autoExclusions.push "provider"
  if p.operations.isSome then autoExclusions := autoExclusions.push "operations"
  if !t.resources.isEmpty then autoExclusions := autoExclusions.push "resources"
  if !t.hosts.isEmpty then autoExclusions := autoExclusions.push "hosts"
  if p.checked.functions.any (fun f => !(f.decl.value matches .function {body := .statements _,..})) then
    autoExclusions := autoExclusions.push "external-body"
  if p.checked.functions.any (fun f => !copyable f.result) then
    autoExclusions := autoExclusions.push "non-copyable-result"
  if p.checked.functions.any (fun f => f.params.any fun (_,ty) => !copyable ty) then
    autoExclusions := autoExclusions.push "non-copyable-parameter"
  return Export.Input.prepare {
    entry := (entries[0]?.bind fun n => symbols[n]?).getD ""
    procedures := declarations
    symbols, preamble, reserved, imported, calls, autoExclusions, entryChecks
    authored := some authored
    sourceFiles := p.graph.modules.size > 1 || p.failureScopes.marked
    hostSchemas := !t.hosts.isEmpty
    path := root.label
  }

def exportInput (p : Program) (entry : String) (outputDir : Option FilePath := none) :=
  p.exportInputs #[entry] outputDir

end Program
end Vive.Surface
