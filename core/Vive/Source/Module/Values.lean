-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Snapshot
import Vive.Source.Module.Binding

namespace Vive.Source

def graphImports (graph : Surface.ModuleGraph) : Array FileImport :=
  if graph.frames.isEmpty then #[] else fileImports graph.modules[0]!.source (some (frameRoot graph).unit)

/-- Physical edges are stored in reverse visit order. Inferred providers
    follow the authored imports, even when the unit mixes both forms. -/
def Files.providerRoots (files : Files) (path : String) (authored : Nat) : List String :=
  (files.dependencies.getD path []).reverse.drop authored

/-- Reconstruct the same checked provider interface from the saved closure. -/
def Files.valueCatalog (files : Files) (graph : Surface.ModuleGraph) :
    Except String (Option Surface.Provider.Catalog) := do
  let roots := files.providerRoots graph.modules[0]!.path (graphImports graph).size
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
  Surface.Frontend.admit graph (← files.valueCatalog graph)

def Files.lowerValues (files : Files) (graph : Surface.ModuleGraph) : Except String Surface.Frontend.LinkedModule := do
  let m ← (← files.admitValues graph).lowerLinked
  let owner := graph.modules[0]!
  let types := Surface.Frame.primitiveRecords (some owner.path) owner.parsed
  return {m with unit := {m.unit with declarations := m.unit.declarations ++ types}}

def Files.admitFrame (files : Files) (graph : Surface.ModuleGraph) :
    Except String (String × Surface.Frame.Pending × Option Surface.Frontend) := do
  frameGraph graph (← files.valueCatalog graph)

end Vive.Source
