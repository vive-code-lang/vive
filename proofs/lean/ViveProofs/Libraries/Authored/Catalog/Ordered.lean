-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Shared
import ViveProofs.Libraries.Authored.Catalog.Ordered.Transfer.Pair
import ViveProofs.Libraries.Authored.Catalog.Ordered.Transfer.Field

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

/-- Functional contracts for the declared instance of each ordered
    reader, range, ownership transfer and key or value projection. -/
def registry (rs : List Record) : Registry := fun name types =>
  Lookup.registry rs name types <|> Direction.registry rs name types <|> Shared.registry rs name types <|>
    Transfer.Pair.registry rs name types <|> Transfer.Field.registry rs name types

end ViveProofs.Libraries.Authored.Catalog.Ordered
