-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Projection
import Vive.Surface.Provider.Model
import Vive.Surface.Provider.Errors

namespace Vive.Surface.Provider

def Catalog.load (file : System.FilePath) (others : List System.FilePath := []) : IO Catalog := do
  let sources ← Vive.Source.loadRoots (file :: others)
  match Core.Declarations.ofFiles sources with
  | .ok interface => pure (Catalog.ofInterface interface)
  | .error why => throw <| IO.userError (rejection file why).compress

end Vive.Surface.Provider
