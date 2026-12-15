-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Taken

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- Searching unsuccessfully can rotate, merge and shrink.
    It cannot affect the sparse store or the slot free list. -/
structure Missed (v out : Arena) : Prop where
  store : out.toStore=v.toStore
  links : out.links=v.links
  free : out.free=v.free
  top : out.top=v.top
  topNode : out.topNode=v.topNode
  tree : Indexed out
  pages : out=v ∨ Custody v out

theorem Missed.same (x : Indexed v) : Missed v v := ⟨rfl,rfl,rfl,rfl,rfl,x,.inl rfl⟩

def restore (v : Arena) (u : Indices) (width : u.size < UInt64.size) (addr head : Nat) : Arena :=
  {v with nodes:=u,words:=width,root:=addr,freeNode:=head.toUInt64}

theorem missed (s : Placed v a h) (space : v.cells.size ≤ v.links.size)
    (red : Reduced v.nodes w (h+1) a b v.freeNode.toNat f old)
    (kept : b.slots=a.slots) (reset : Shrink.Reset w u b c h d f head more) (width : u.size < UInt64.size) :
    Missed v (restore v u width c.addr head) := by
  let out := restore v u width c.addr head
  have full := red.custody.trans reset.custody s.root.distinct
  have natural := full.free_.fit (UInt64.toNat_lt _) width
  have head_ : out.freeNode.toNat=head := UInt64.toNat_ofNat_of_lt' natural
  have eq := reset.order.trans kept
  have placed : Placed out c d := ⟨reset.tree,rfl,eq ▸ s.length,eq ▸ s.keys⟩
  change Missed v out
  refine ⟨rfl,rfl,rfl,rfl,rfl,⟨space,.inr ⟨c,d,placed⟩⟩,.inr ⟨a,c,h,d,more++old,s,placed,reset.depth,?_⟩⟩
  rw [head_];exact full

end ViveProofs.Libraries.BTree.Pages
