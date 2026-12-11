-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Input
import Vive.Core.HostOwned
import Vive.Source.Module

namespace Vive.Compiler.Coverage
open Core

def loadFile (path : System.FilePath) (library : Option System.FilePath := none)
    (grants : Option String := none) : IO FileInput := do
  let configure := grants.elim pure HostOwned.bindMetadata
  let files ← Source.load (library.getD path)
  if library.isNone then
    return ← IO.ofExcept (FileInput.admit files configure)
  let provider ← IO.ofExcept (ProviderSource.admit files configure)
  IO.ofExcept (provider.bind (← Surface.ModuleGraph.load path))

end Vive.Compiler.Coverage
