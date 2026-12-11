-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Snapshot
import Vive.Source.Module.Binding

namespace Vive.Source

/-- Project the provider roots recorded for a lexical value module. Replay
    uses the same dependency edges and bytes as the original admission. -/
def Files.admitValues (files : Files) (graph : Surface.ModuleGraph) : Except String Surface.Frontend := do
  let roots := files.dependencies.getD graph.modules[0]!.path []
  if roots.isEmpty then return ← Surface.Frontend.admit graph
  let selected := Reachable.visit files.dependencies {} roots
  let providers : Files := {
    texts := files.texts.filter fun (key,_) => selected.contains key
    dependencies := files.dependencies.filter fun key _ => selected.contains key
    frames := files.frames.filter fun key _ => selected.contains key
    surfaceModules := files.surfaceModules.filter fun key _ => selected.contains key
  }
  let api ← Core.Declarations.ofFiles (← providers.bindFrameImports)
  Surface.Frontend.admit graph (some (Surface.Provider.Catalog.ofInterface api))

end Vive.Source
