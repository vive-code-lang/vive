-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Input
import Vive.Core.HostOwned
import Vive.Source.Module

namespace Vive.Compiler.Coverage
open Core

def loadFile (path : System.FilePath) (library : Option System.FilePath := none)
    (grants : Option String := none) : IO FileInput := do
  let configure := grants.elim pure HostOwned.bindMetadata
  let providers ← Surface.ModuleGraph.providerPaths library.toList
  let files ← Source.loadEntry path [] providers
  IO.ofExcept (FileInput.admit files configure)

end Vive.Compiler.Coverage
