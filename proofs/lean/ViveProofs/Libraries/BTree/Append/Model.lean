-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Members
import ViveProofs.Libraries.BTree.Append.Code
import ViveProofs.Libraries.BTree.Insert.Available

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)
open Resident.Stable (Indices)

def capacity (t : Trees) := Vacancy.Init.capacity (t.a.n + t.b.n)

structure Room (t : Trees) : Prop where
  left : Into.Fits t.a t.depthA
  right : Into.Fits t.b t.depthB
  reset : Into.Reuse.sized t.b

structure Buffer (t : Trees) (m : Memory) where
  base : Arena
  image : base.object = Vacancy.Allocation.image m (capacity t)
  order : base.projection = t.a.projection
  zero : base.n = 0
  free : base.free = 0
  freeNode : base.freeNode = 0
  size : base.cells.size = capacity t
  reserve : 20*(capacity t/4+3) ≤ base.nodes.size
  links : capacity t ≤ base.links.size

theorem Buffer.space (b : Buffer t m) : 40+5*capacity t≤b.base.nodes.size := by have := b.reserve;omega

def Buffer.dense (b : Buffer t m) := Dense.fromEmpty b.base.toStore b.zero

def Buffer.fresh (t : Trees) (fits : t.a.n+t.b.n < UInt64.size) (h : Vacancy.Allocation.Receipt pol m (capacity t) true mem) :
    Buffer t m :=
  let data := Vacancy.Allocation.model m (capacity t) (Vacancy.Init.fits fits) (h.success.mp rfl).1
  { base := data.model t.a.projection
    image := rfl
    order := rfl
    zero := rfl
    free := rfl
    freeNode := rfl
    size := Array.size_replicate
    links := by change _≤(Vacancy.Allocation.links m (capacity t)).size;rw [Resident.Stable.Scratch.size_fresh];omega
    reserve := by
      have pos : capacity t ≠ 0 := by unfold capacity Vacancy.Init.capacity; omega
      change 20*(capacity t/4+3) ≤ (Vacancy.Allocation.nodes m (capacity t)).size
      rw [Resident.Stable.Scratch.size_fresh]
      unfold Vacancy.Words.words Vacancy.Words.regions
      rw [if_neg pos]
      omega }

def rebuilt (base : Arena) (dst : Dense) (w : Indices) (top : Nat) (size : w.size = base.nodes.size) : Arena :=
  {base with
    toStore := dst.toStore
    nodes := w
    words := size.symm ▸ base.words
    top := dst.n.toUInt64
    root := 20
    topNode := top.toUInt64}

structure Recycled (v out : Arena) : Prop where
  valid : Valid out
  ready : Insert.Available v → Insert.Available out
  order : out.projection = v.projection
  empty : out.n = 0
  nodes : v.nodes.Same out.nodes
  links : v.links.Same out.links
  storage : ∃ s : Side v v.n, out.cells = s.cells ∧ out.object = Into.Reuse.image v s.cursor

/-- Both empty cases avoid allocation. A refusal retains the inputs.
    A merge releases displaced left pairs in order, then the old
    left storage, and recycles the old right arenas for reuse. -/
inductive Outcome (t : Trees) (pol : RunPolicy) (m : Memory) : Bool → Arena → Arena → Memory → Prop where
  | unchanged (empty : t.b.n=0) : Outcome t pol m true t.a t.b m
  | swapped (empty : t.a.n=0) (live : 0 < t.b.n) : Outcome t pol m true t.b t.a m
  | overflow (wide : UInt64.size ≤ t.a.n+t.b.n) : Outcome t pol m false t.a t.b m
  | denied (l : 0 < t.a.n) (r : 0 < t.b.n) (fits : t.a.n+t.b.n < UInt64.size)
      (refused : Vacancy.Allocation.Receipt pol m (capacity t) false out) : Outcome t pol m false t.a t.b out
  | merged (l : 0 < t.a.n) (r : 0 < t.b.n) (fits : t.a.n+t.b.n < UInt64.size)
      (granted : Vacancy.Allocation.Receipt pol m (capacity t) true mem) (b : Buffer t m)
      (merged : History t b.dense mem t.a.n t.b.n dst after)
      (built : Repack.Built dst.toStore b.base.nodes 20 40 0 dst.n h nodes stop)
      (saved : Recycled t.b spare) :
      Outcome t pol m true (rebuilt b.base dst nodes stop built.size) spare (Into.Empty.dispose t.a after)

theorem Outcome.valid (ok : Outcome t pol m yes a b out) : Valid a ∧ Valid b := by
  have left := Relations.checked t.left
  have right := Relations.checked t.right
  cases ok with
  | unchanged _ | overflow _ | denied _ _ _ _ => exact ⟨left,right⟩
  | swapped _ _ => exact ⟨right,left⟩
  | @merged _ dst _ h nodes stop _ _ _ _ _ buf _ built saved =>
    have tree := built.tree (rebuilt buf.base dst nodes stop built.size) ⟨rfl,rfl,fun _ _ => rfl⟩
    rw [Nat.zero_add] at tree
    exact ⟨.inr ⟨h+1,tree⟩,saved.valid⟩

theorem Outcome.bindings (ok : Outcome t pol m true a b out) :
    b.n = 0 ∧ ∀ item, contains a.toStore item ↔ members t t.a.n t.b.n item := by
  cases ok with
  | unchanged empty => exact ⟨empty,by intro x;simp [contains,members,solitary,empty]⟩
  | swapped empty _ => exact ⟨empty,by intro x;simp [contains,members,empty]⟩
  | merged _ _ _ _ _ trace _ saved => exact ⟨saved.empty,trace.membership⟩

end ViveProofs.Libraries.BTree.Append
