-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Priority.Core
import ViveProofs.Libraries.BinaryHeap.Vector
import ViveProofs.Libraries.BinaryHeap.Range.Sort

namespace ViveProofs.Libraries.Authored.Catalog.Priority

open Vive.Core Reference Library
open Ordered (Budget reader keyed)
open BinaryHeap (object)

structure VectorAt (k : StructuralKeys.Plan) extends Buffer where
  ready : BinaryHeap.Ready k values

open BinaryHeap in
def build : Keyed.Model VectorAt := fun k s =>
  s.toBudget.spec (Vector.args (.buffer s.cap s.values)) (Vector.heap k s.cap s.values s.mem)

def adopt (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Vector.adopt","A vector of residents ready for the declared order",
    "Transfers its storage to a max-heap after exchanging whole residents",
    "Always succeeds","Preserves size, capacity and memory"⟩
  build BinaryHeap.Vector.from? (fun g x => BinaryHeap.Vector.adopt g x.ready x.cap)

open BinaryHeap in
def drain : Keyed.Model HeapAt := fun k s =>
  s.toBudget.spec (Vector.args (object s.cap s.values)) (Vector.sorted k s.cap s.values s.mem)

def intoSorted (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Vector.sort","A max-heap under the declared order",
    "Transfers its storage to a sorted vector after exchanging whole residents",
    "Always succeeds","Preserves size, capacity and memory"⟩
  drain BinaryHeap.Vector.into? (fun g x => BinaryHeap.Vector.sort g x.heap x.cap)

structure RangeAt (k : StructuralKeys.Plan) extends VectorAt k where
  lo : UInt64
  hi : UInt64

open BinaryHeap in
def span : Keyed.Model RangeAt := fun k s =>
  s.toBudget.spec (Range.args s.cap s.values s.lo.toNat s.hi.toNat)
    (Range.post k s.cap s.values s.lo.toNat s.hi.toNat s.mem)

def sortRange (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Range.worker","A vector of residents ready for the declared order and two word bounds",
    "Sorts the half-open range by exchanging whole residents within it",
    "Reversed or out-of-range bounds return the vector intact","Preserves both bounds, size, capacity and memory"⟩
  span BinaryHeap.Range.inspect (fun g x => BinaryHeap.Range.worker g x.cap x.ready x.lo.toNat_lt x.hi.toNat_lt)

end ViveProofs.Libraries.Authored.Catalog.Priority
