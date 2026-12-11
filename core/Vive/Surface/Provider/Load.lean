-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Projection
import Vive.Surface.Provider.Model
import Vive.Surface.Provider.Errors

namespace Vive.Surface.Provider

private structure Input where
  roots : List System.FilePath
  sources : Source.Texts
  redirects : Array (String × String)
  imports : List (String × List String)
  deriving BEq

/-- Keep the last successful projection inside one request server. Profiles
    and permissions belong to each client, outside this shared catalog. -/
structure Session where
  private mk ::
  private previous : IO.Ref (Option (Input × Catalog))

def Session.create : IO Session := do
  return ⟨← IO.mkRef none⟩

private def project (file : System.FilePath) (files : Source.Files) : IO Catalog := do
  let sources ← IO.ofExcept files.bindFrameImports
  match Core.Declarations.ofFiles sources with
  | .ok interface => pure (Catalog.ofInterface interface)
  | .error why => throw <| IO.userError (rejection file why).compress

/-- Resolve imports and read the current sources even on a memo hit. The same
    texts can describe different calls after an import is redirected. -/
def Catalog.load (file : System.FilePath) (others : List System.FilePath := [])
    (session? : Option Session := none) : IO Catalog := do
  let roots := file :: others
  let files ← Source.captureRoots roots [] {}
  let some session := session? | return ← project file files
  let (sources,redirects) := files.sourceSnapshot
  let input : Input := {roots, sources, redirects, imports := files.dependencies.toList}
  if let some (old,catalog) ← session.previous.get then
    if old == input then return catalog
  let catalog ← project file files
  session.previous.set (some (input,catalog))
  return catalog

end Vive.Surface.Provider
