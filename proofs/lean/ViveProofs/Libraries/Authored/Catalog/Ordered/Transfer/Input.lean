-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.Model
import ViveProofs.Libraries.BTree.Into.Capture

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

namespace Transfer

open BTree.Into

structure Capacity extends Budget where
  size : UInt64

structure Tree extends Budget where
  v : Arena
  z : Nat
  fit : Into.Fits v z

structure Sized extends Tree where
  capacity : Into.Reuse.sized v

structure Position extends Tree where
  x : Range.Interval
  s : Into.Cursor
  active : Into.Consuming v s x

structure Recycle extends Position where
  capacity : Into.Reuse.sized v

def init (x : Capacity) (set : Bool) :=
  x.toBudget.spec (Vacancy.Init.args x.size.toNat none) fun ok dst mem =>
    let cap := Vacancy.Init.capacity x.size.toNat
    let out := Vacancy.Allocation.value x.mem cap ok
    dst = Vacancy.Init.args x.size.toNat (if set then out.map Into.Projection.wrap else out) ∧
      Vacancy.Allocation.Receipt x.policy x.mem cap ok mem

def Tree.image (x : Tree) (set : Bool) := Into.Projection.Create.source x.v set
def count (x : Budget) (item : Value) (n : Nat) := x.exact_ #[IndexedSort.ref item,none] true #[IndexedSort.ref item,IndexedSort.reg n] x.mem

def Position.image_ (x : Position) (wrapped : Bool) :=
  let val := Into.value x.v x.s x.x
  if wrapped then Into.Projection.wrap val else val

def release (x : Position) (wrapped : Bool) :=
  let val := Into.Empty.finish x.v x.s x.x
  x.toBudget.exact_ #[some (x.image_ wrapped)] (!decide x.x.live)
    #[if wrapped then val.map Into.Projection.wrap else val] (Into.Empty.result x.v x.x x.mem)

def discard (x : Position) (wrapped : Bool) :=
  x.toBudget.exact_ #[some (x.image_ wrapped)] true #[none] (Into.Drop.finish x.v x.x x.mem)

def cleared (x : Tree) (set : Bool) :=
  let next := Vacancy.Allocation.image x.mem 0
  x.toBudget.exact_ #[some (x.image set)] true #[some (if set then Into.Projection.wrap next else next)]
    (Into.Clear.finish x.v x.mem)

def kept (x : Sized) (set : Bool) := x.toBudget.spec #[some (x.image set)] fun ok dst mem =>
  ∃ c, ok = true ∧ dst = #[some (if set then Into.Projection.wrap (Into.Reuse.image x.v c) else Into.Reuse.image x.v c)] ∧
    mem = Into.ClearReuse.mem x.v x.mem ∧ Into.Consuming x.v c (Into.ClearReuse.end_ x.v)

def originate (x : Tree) (set wrapped : Bool) :=
  let v := Into.value x.v (Into.begin_ x.v) (Into.whole x.v)
  x.toBudget.exact_ #[some (x.image set),none] true #[none,some (if wrapped then Into.Projection.wrap v else v)] x.mem

def exhausted := "Remaining interval is empty, with vacant output and original iterator"
def fit := domain ++ " with reserved node and link capacity"
def owned := fit ++ " and a valid consuming iterator"
def acq := "Creates a valid empty tree with at least four reserved slots"
def refuse := "Node count overflows or any of the three allocations is denied"
def returned := "Preserves reserve, retires partially allocated storage in reverse allocation order"
def reusing := "Reuses the original backing allocations and resets the empty root"
def clearing := "Disposes keys before payloads in ascending order"
def opened := "Transfers the complete collection, using its link array as two stacks"
def next := "Transfers the original resident from the designated end, leaving its slot vacant"
def tracks := "Maintains the exact remaining interval and both disjoint traversal stacks"
def preserved := "Preserves occupied iterator on refusal"
def occupied := "At least one resident remains"
def retiring := "Releases the original empty allocations and retires their identities"
def dropInfo := "No remaining collection"
def lengthInfo := "Returns the number of remaining residents"

end Transfer

end ViveProofs.Libraries.Authored.Catalog.Ordered
