-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Projection
import Vive.Surface.Provider.Model
import Vive.Surface.Provider.Errors

namespace Vive.Surface.Provider

def Catalog.load (file : System.FilePath) (others : List System.FilePath := [])
    (session? : Option Core.Declarations.Session := none) : IO Catalog := do
  match ← Core.Declarations.queryRoots (file :: others) session? with
  | .ok interface => return Catalog.ofInterface interface
  | .error why => throw <| IO.userError (rejection file why).compress

end Vive.Surface.Provider
