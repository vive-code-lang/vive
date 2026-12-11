-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Snapshot
import Vive.Source.Module.Binding

namespace Vive.Source

def graphImports (graph : Surface.ModuleGraph) (pending? : Option Surface.Frame.Pending := none) : Array FileImport :=
  if graph.frames.isEmpty then #[] else
    let frame := match pending? with
      | some p => p
      | none => frameRoot graph
    fileImports graph.modules[0]!.source (some frame.unit)

/-- Physical edges are stored in reverse visit order. Inferred providers
    follow the authored imports, even when the unit mixes both forms. -/
def Files.providerRoots (files : Files) (path : String) (authored : Nat) : List String :=
  (files.dependencies.getD path []).reverse.drop authored

/-- Reconstruct the same checked provider interface from the saved closure. -/
def Files.valueCatalog (files : Files) (graph : Surface.ModuleGraph) (pending? : Option Surface.Frame.Pending := none) :
    Except String (Option Surface.Provider.Catalog) := do
  let roots := files.providerRoots graph.modules[0]!.path (graphImports graph pending?).size
  if roots.isEmpty then return none
  let selected := Reachable.visit files.dependencies {} roots
  let providers : Files := {
    texts := files.texts.filter fun (key,_) => selected.contains key
    dependencies := files.dependencies.filter fun key _ => selected.contains key
    frames := files.frames.filter fun key _ => selected.contains key
    surfaceModules := files.surfaceModules.filter fun key _ => selected.contains key
  }
  let api ← Core.Declarations.ofFiles (← providers.bindFrameImports)
  return some (Surface.Provider.Catalog.ofInterface api)

def Files.admitValues (files : Files) (graph : Surface.ModuleGraph) : Except String Surface.Frontend := do
  -- A frame import can start a new value graph. Its entry is still a
  -- dependency, including when replaying a captured graph.
  let entry := graph.modules[0]!
  if (Surface.Operations.selected? entry.parsed).isSome then
    for (_,imports) in files.dependencies do
      if imports.contains entry.path then Surface.Operations.checkImport entry.label entry.parsed
  Surface.Frontend.admit graph (← files.valueCatalog graph)

def Files.lowerValues (files : Files) (graph : Surface.ModuleGraph) :
    Except String (Surface.Frontend.LinkedModule × Surface.Frontend) := do
  let front ← files.admitValues graph
  let m ← front.lowerLinked
  let owner := graph.modules[0]!
  let types := Surface.Frame.primitiveRecords (some owner.path) owner.parsed
  return ({m with unit := {m.unit with declarations := m.unit.declarations ++ types}},front)

def Files.admitFrame (files : Files) (graph : Surface.ModuleGraph) :
    Except String (String × Surface.Frame.Pending × Option Surface.Frontend) := do
  let places := frameRoot graph
  lowerFrameValues graph places (← files.valueCatalog graph (some places))

end Vive.Source
