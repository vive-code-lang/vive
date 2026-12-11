-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Input
import Vive.Core.HostOwned
import Vive.Source.Module

namespace Vive.Compiler.Coverage
open Core

def loadFile (path : System.FilePath) (library : Option System.FilePath := none)
    (grants : Option String := none) : IO FileInput := do
  let configure := grants.elim pure HostOwned.bindMetadata
  let some library := library
    | return ← IO.ofExcept (FileInput.admit (← Source.load path) configure)
  let graph ← Surface.ModuleGraph.load path
  if graph.frames.isEmpty then
    let provider ← IO.ofExcept (ProviderSource.admit (← Source.load library) configure)
    return ← IO.ofExcept (provider.bind graph)
  let providers ← Surface.ModuleGraph.providerPaths [library]
  let (files,_) ← Source.loadEntry path [] (some graph) providers
  IO.ofExcept (FileInput.admit files configure)

end Vive.Compiler.Coverage
