-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Fill

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena}

structure Buffer (x : Slice v) (small : Arena) : Prop where
  empty : small.n=0
  cells : small.cells=Array.replicate x.capacity none
  links : x.capacity≤small.links.size
  room : 20*(x.capacity/4+3)≤small.nodes.size
  freeNode : small.freeNode=0
  top : small.top=0
  free : small.free=0

theorem Buffer.fresh (x : Slice v) (yes : Vacancy.Allocation.Receipt pol m x.capacity true out) :
    ∃ small : Arena, small.object=Vacancy.Allocation.image m x.capacity ∧ Buffer x small := by
  let alloc := Vacancy.Allocation.model m x.capacity (Vacancy.Init.fits x.fit) (yes.success.mp rfl).1
  let base := alloc.model v.projection
  have links : base.links.size=x.capacity := Resident.Stable.Scratch.size_fresh
  have words : base.nodes.size=Vacancy.Words.words x.capacity := Resident.Stable.Scratch.size_fresh
  have pos : x.capacity≠0 := by unfold Slice.capacity Vacancy.Init.capacity;omega
  exact ⟨base,rfl,rfl,rfl,by omega,by rw [words,Vacancy.Words.words,if_neg pos,Vacancy.Words.regions];omega,rfl,rfl,rfl⟩

theorem Buffer.space (b : Buffer x u) : 40+5*x.n≤u.nodes.size := by
  have := b.room
  have := x.limit
  omega

namespace Slice

variable (x : Slice v)

def packed (nodes links : Indices) (top : Nat) (words : nodes.size<UInt64.size) : Arena :=
  ⟨x.dense.toStore,nodes,links,20,top.toUInt64,0,x.n.toUInt64,0,words⟩

theorem ready (b : Buffer x u) (nodes : u.nodes.Same w) (links : u.links.Same l)
    (built : Repack.Built x.dense.toStore z 20 40 0 x.n h w stop) :
    Insert.Available (x.packed w l stop (nodes.size.symm ▸ u.words)) := by
  let dst := x.packed w l stop (nodes.size.symm ▸ u.words)
  have count : dst.n=x.n := rfl
  have size : dst.cells.size=x.capacity := x.size
  have top : dst.top.toNat=x.n := UInt64.toNat_ofNat_of_lt' x.fit
  have next : dst.cells.size≤dst.links.size := by rw [size];exact links.size.symm ▸ b.links
  have slots : Insert.SlotsReady dst [] :=
    ⟨next,by rw [top,size];exact x.limit,top,fun _ low => by rw [top];exact low,.nil,by simp,rfl,.nil⟩
  have room : 20*(dst.cells.size/4+3)≤dst.nodes.size := by rw [size];exact nodes.size.symm ▸ b.room
  obtain ⟨row,stock⟩ := built.stock (v:=dst) rfl rfl rfl room
  exact ⟨⟨_,slots⟩,.inr ⟨row,_,_,stock⟩⟩

structure Kept (u : Arena) : Prop extends x.Bindings u.toStore where
  slot : ∀ i, i<x.n → u.slot i=v.slot (x.start+i)
  nodes : v.nodes.Same u.nodes
  links : v.links.Same u.links
  cells : u.cells.size=v.cells.size
  top : u.top=v.top
  ready : Insert.Available u

end Slice

/-- The original arena retains its sparse slots. Moved bindings
    occupy dense slots in their original order. -/
structure Pieces (x : Entry.Needle v) (small u dst : Arena) : Prop where
  kept : (staying x).Kept u
  dense : dst.toStore=(moving x).dense.toStore
  nodes : small.nodes.Same dst.nodes
  links : small.links.Same dst.links
  ready : Insert.Available dst

end ViveProofs.Libraries.BTree.Divide
