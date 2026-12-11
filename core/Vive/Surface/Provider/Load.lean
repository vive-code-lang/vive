-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Projection
import Vive.Surface.Provider.Model
import Vive.Surface.CoreRejection

namespace Vive.Surface.Provider

/-- Keep the exact provider closure available to clients that track edits. -/
def Catalog.capture (file : System.FilePath) (others : List System.FilePath)
    (session? : Option Core.Declarations.Session) (supplied : Source.Texts) : IO (Catalog × Source.Files) := do
  let (files,public) ← Core.Declarations.readPublic (file :: others) session? supplied
  match public.get with
  | .ok interface => return (Catalog.ofInterface interface,files)
  | .error why => throw <| IO.userError (CoreRejection.declarations file why).compress

def Catalog.load (file : System.FilePath) (others : List System.FilePath := [])
    (session? : Option Core.Declarations.Session := none) : IO Catalog :=
  Prod.fst <$> Catalog.capture file others session? []

end Vive.Surface.Provider
