-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Priority.Core
import ViveProofs.Libraries.BinaryHeap.Append.Worker

namespace ViveProofs.Libraries.Authored.Catalog.Priority.Joining

open Vive.Core Reference Library
open Ordered (Budget reader keyed)
open BinaryHeap (object)

structure Pair (k : StructuralKeys.Plan) extends Budget where
  lhs : BinaryHeap.Append.HeapAt k
  rhs : BinaryHeap.Append.HeapAt k

open BinaryHeap.Append in
def joined : Keyed.Model Pair := fun _ s =>
  s.toBudget.spec (pair s.lhs s.rhs) (post s.lhs s.rhs s.policy s.mem)

def append (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Append.worker","Two max-heaps with representable capacities under the same declared order",
    "Moves all residents into the first heap and leaves the second empty. Reuses the selected backing or reserves the shortfall",
    "Length overflow or denied growth returns both heaps intact",
    "Preserves every resident and accounts for capacity transfer and reservation"⟩
  joined BinaryHeap.Append.inspect (fun g x => BinaryHeap.Append.worker g x.lhs x.rhs)

end ViveProofs.Libraries.Authored.Catalog.Priority.Joining
