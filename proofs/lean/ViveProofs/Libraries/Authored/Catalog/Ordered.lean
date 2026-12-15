-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.SetRange
import ViveProofs.Libraries.Authored.Catalog.Ordered.Iterators
import ViveProofs.Libraries.Authored.Catalog.Ordered.Mutation
import ViveProofs.Libraries.Authored.Catalog.Ordered.SetVisits
import ViveProofs.Libraries.Authored.Catalog.Ordered.Filtering
import ViveProofs.Libraries.Authored.Catalog.Ordered.Bulk
import ViveProofs.Libraries.Authored.Catalog.Ordered.Partition
import ViveProofs.Libraries.Authored.Catalog.Ordered.Erasure
import ViveProofs.Libraries.Authored.Catalog.Ordered.Insertion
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
  let families := [Lookup.registry,Direction.registry,Shared.registry,sharedViews,SetTest.registry,SetAlgebra.registry,
    Tickets.registry,Mutation.registry,Visits.registry,SetVisits.registry,Filtering.registry,
    Transfer.Pair.registry,Transfer.Field.registry,Bulk.registry,Partition.registry,Erasure.registry,Insertion.registry]
  families.findSome? fun rule => rule rs name types

end ViveProofs.Libraries.Authored.Catalog.Ordered
