-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.FileSource
import Vive.Surface.Frontend
import Vive.Compiler.Correspondence.Frame.Operation
import Vive.Core.Declarations.Checked
import Vive.Core.Result.Attach

namespace Vive.Compiler.Coverage
open Core

/-- A source provider admitted before parsing the client's imports. -/
structure ProviderSource where
  files : Correspondence.FileSource
  modules : List Source.Module
  loaded : files.toFiles.modules = .ok modules
  catalog : Surface.Provider.Catalog
  configure : Program → Result Program

def ProviderSource.admit (files : Source.Files) (configure : Program → Result Program := pure) :
    Result ProviderSource := do
  let src := Correspondence.FileSource.of files
  let ⟨modules,loaded⟩ ← Result.attach src.parsed.get
  let declared ← Frontend.declarations modules
  let catalog ← configure declared.program >>= fun p => Declarations.ofProgram p
  return ⟨src,modules,loaded,Surface.Provider.Catalog.ofInterface catalog,configure⟩

/-- A client admitted against this catalog and checked alongside its providers. -/
structure ProviderSource.Client (s : ProviderSource) (graph : Surface.ModuleGraph) where
  front : Surface.Frontend
  program : Checked
  ordinary : graph.frames.isEmpty
  admitted : Surface.Frontend.admit graph (some s.catalog) = .ok front
  checked : ∃ client, Compiler.check (client :: s.modules) s.configure = .ok program

/-- Share the provider across independent client edits. Only a proof report
    needs to retain the client's lexical catalog. -/
def ProviderSource.link (s : ProviderSource) (graph : Surface.ModuleGraph) : Result (s.Client graph) := do
  if h : graph.frames.isEmpty then
    let ⟨front,admitted⟩ ← Result.attach (Surface.Frontend.admit graph (some s.catalog))
    let origin := graph.modules[0]!.path
    let unit ← match front.operations with
      | some ops => do
        let ds ← ops.members.mapM fun u => Correspondence.Frame.operation u origin
        pure {file := some origin,declarations := ds}
      | none => front.lowerModule
    let client := {unit with dependencies := [s.files.texts.head!.1]}
    let ⟨program,checked⟩ ← Result.attach (Compiler.check (client :: s.modules) s.configure)
    return ⟨front,program,h,admitted,client,checked⟩
  else throw "framed modules bind providers through explicit imports or a project manifest"

end Vive.Compiler.Coverage
