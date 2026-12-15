-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.SetRange
import ViveProofs.Libraries.Authored.Catalog.Ordered.Iterators
import ViveProofs.Libraries.Authored.Catalog.Ordered.Mutation
import ViveProofs.Libraries.Authored.Catalog.Ordered.SetVisits
import ViveProofs.Libraries.Authored.Catalog.Ordered.Filtering
import ViveProofs.Libraries.Authored.Catalog.Ordered.Transfer.Pair
import ViveProofs.Libraries.Authored.Catalog.Ordered.Transfer.Field

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

def sharedViews (rs : List Record) : Registry := fun name types =>
  match types, BTree.Shared.ops.find? (·.name == name) with
  | k::_,some (.range_ r) => some (SetRange.rule r rs k)
  | k::_,some (.iter f r) => some (Iterators.rule f r rs k)
  | _,_ => none

/-- Functional contracts for the declared instance of each ordered
    reader, range, ownership transfer and key or value projection. -/
def registry (rs : List Record) : Registry := fun name types =>
  Lookup.registry rs name types <|> Direction.registry rs name types <|> Shared.registry rs name types <|>
    sharedViews rs name types <|> SetTest.registry rs name types <|> SetAlgebra.registry rs name types <|>
    Tickets.registry rs name types <|> Mutation.registry rs name types <|> Visits.registry rs name types <|>
    SetVisits.registry rs name types <|> Filtering.registry rs name types <|> Transfer.Pair.registry rs name types <|>
    Transfer.Field.registry rs name types

end ViveProofs.Libraries.Authored.Catalog.Ordered
