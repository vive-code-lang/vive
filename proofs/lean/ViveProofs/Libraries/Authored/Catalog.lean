-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Basic
import ViveProofs.Libraries.Authored.Catalog.Map
import ViveProofs.Libraries.Authored.Catalog.Deque
import ViveProofs.Libraries.Authored.Catalog.Vector
import ViveProofs.Libraries.Authored.Catalog.Set

/-! Select an independent specification by authored procedure
    name and type tuple. The reader checks its implementation
    in the selected graph. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

def registry : Registry := fun name types => Catalog.basic name types <|> Catalog.set name types <|> Catalog.Vector.get name types <|> Catalog.Deque.get name types <|> Catalog.Map.get name types

end ViveProofs.Libraries.Authored
