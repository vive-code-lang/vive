-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Export.Document

namespace Vive.Surface.Export
open Source

structure Product where
  entry : String
  declarations : Array Declaration

/-- A standalone wrapper owns `main` and needs a fresh name for its worker. -/
def boundName (imported : Std.HashSet String) (occupied : String → Bool)
    (stem : String) : Except String String := do
  if imported.contains "main" then
    throw "Standalone execution needs 'main'. Rename the provider's 'main' or make it private."
  let mut name := stem
  while occupied name do name := name ++ "_"
  return name

end Vive.Surface.Export
