-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.ResidentSort
import ViveProofs.Libraries.Authored.Catalog.Ordered
import ViveProofs.Libraries.Authored.Catalog.ViewSort
import ViveProofs.Libraries.Authored.Catalog.RowsByKey
import ViveProofs.Libraries.Authored.Structural.Catalog
import ViveProofs.Libraries.Authored.Catalog.Separator
import ViveProofs.Libraries.Authored.Catalog.Decision
import ViveProofs.Libraries.Authored.Catalog.SliceSearch
import ViveProofs.Libraries.Authored.Catalog.Basic
import ViveProofs.Libraries.Authored.Catalog.MutableRing
import ViveProofs.Libraries.Authored.Catalog.DequeFilter
import ViveProofs.Libraries.Authored.Catalog.Numbers
import ViveProofs.Libraries.Authored.Catalog.Joining
import ViveProofs.Libraries.Authored.Catalog.Within
import ViveProofs.Libraries.Authored.Catalog.Cloning
import ViveProofs.Libraries.Authored.Catalog.Producer
import ViveProofs.Libraries.Authored.Catalog.Compacting
import ViveProofs.Libraries.Authored.Catalog.UTF16
import ViveProofs.Libraries.Authored.Catalog.Unicode
import ViveProofs.Libraries.Authored.Catalog.Characters
import ViveProofs.Libraries.Authored.Catalog.ByteConstruction
import ViveProofs.Libraries.Authored.Catalog.ByteTransfer
import ViveProofs.Libraries.Authored.Catalog.TextViews
import ViveProofs.Libraries.Authored.Catalog.Boundaries
import ViveProofs.Libraries.Authored.Catalog.FixedRows
import ViveProofs.Libraries.Authored.Catalog.DenseTransfer
import ViveProofs.Libraries.Authored.Catalog.Planes
import ViveProofs.Libraries.Authored.Catalog.Cursors
import ViveProofs.Libraries.Authored.Catalog.ByteFields
import ViveProofs.Libraries.Authored.LinkedKeys.Loop
import ViveProofs.Libraries.Authored.Catalog.LinkedTransfer
import ViveProofs.Libraries.Authored.Catalog.LinkedExtract
import ViveProofs.Libraries.Authored.Catalog.LinkedSequence
import ViveProofs.Libraries.Authored.Catalog.LinkedRemoval
import ViveProofs.Libraries.Authored.Catalog.Linked
import ViveProofs.Libraries.Authored.Catalog.LinkedOwned
import ViveProofs.Libraries.Authored.Catalog.VectorInto
import ViveProofs.Libraries.Authored.Catalog.VectorDrain
import ViveProofs.Libraries.Authored.Catalog.Capacity
import ViveProofs.Libraries.Authored.Catalog.Allocation
import ViveProofs.Libraries.Authored.Catalog.Partitions
import ViveProofs.Libraries.Authored.Catalog.Priority
import ViveProofs.Libraries.Authored.Catalog.Storage
import ViveProofs.Libraries.Authored.Catalog.Collection
import ViveProofs.Libraries.Authored.Catalog.Hash
import ViveProofs.Libraries.Authored.Catalog.Deque
import ViveProofs.Libraries.Authored.Catalog.DequeKeys
import ViveProofs.Libraries.Authored.Catalog.Vector

/-! Select an independent specification by authored procedure
    name and type tuple. The reader checks its implementation
    in the selected graph. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

private def families : List Registry :=
  [Catalog.Vector.get,Catalog.Deque.get,
   Catalog.Windows.registry,Catalog.Linked.registry,Catalog.LinkedOwned.registry,Catalog.Storage.registry,
   Catalog.Partitions.registry,
   Catalog.Allocation.registry,
   Catalog.VectorInto.registry,
   Catalog.VectorDrain.registry,
   Catalog.Capacity.registry,
   Catalog.LinkedRemoval.registry,
   Catalog.LinkedSequence.registry,
   Catalog.LinkedExtract.registry,
   Catalog.LinkedTransfer.registry,
   Catalog.ByteFields.registry,
   Catalog.Cursors.registry,
   Catalog.Planes.registry,
   Catalog.DenseTransfer.registry,
   Catalog.FixedRows.registry,
   Catalog.Boundaries.registry,
   Catalog.TextViews.registry,
   Catalog.ByteConstruction.registry, Catalog.ByteTransfer.registry,
   Catalog.Characters.registry,
   Catalog.Unicode.registry,
   Catalog.UTF16.registry,
   Catalog.Compacting.registry,
   Catalog.Cloning.registry,
   Catalog.Producers.registry,
   Catalog.Within.registry,
   Catalog.Joining.registry,
   Catalog.Numbers.registry,
   Catalog.Retention.registry,Catalog.MutableRing.registry]

def declared (scope : Option Checked) : Registry := fun name types =>
  let rs := (scope.map (·.records)).getD []
  let group := Catalog.Priority.registry rs ::
    Catalog.ResidentSort.registry rs :: Catalog.ViewSort.registry rs :: Catalog.RowsByKey.registry rs ::
    Catalog.Separator.registry rs :: Catalog.Decision.registry rs :: Catalog.SliceSearch.registry rs ::
    Catalog.DequeSearch.registry rs :: Membership.registry rs :: Structural.registry ::
    Catalog.basic :: Catalog.hash scope :: families
  Catalog.Ordered.registry rs name types <|> group.findSome? (fun family => family name types)
def registry : Registry := declared none
/-- Keep the original module spelling when an import renames a procedure. -/
def Inventory.rules (lib : Inventory files) : Registry :=
  let own := lib.declarations.program.procs.filter (fun p => p.origin == lib.root)
  let lookup := declared (some lib.checked)
  fun name types =>
    match own.find? (·.sourceName == name) with
    | none => lookup name types
    | some p =>
      let original := lib.spelling p
      lookup original types <|> (if original == name then none else lookup name types) <|>
        if original.startsWith "#`zero_" then Catalog.Allocation.derivedZero lib.checked p types else none

end ViveProofs.Libraries.Authored
