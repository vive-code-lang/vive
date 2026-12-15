-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Placed

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- Erasure requires a writable free link at every sparse slot
    and separation between all reachable node pages. -/
structure Indexed (v : Arena) : Prop where
  links : v.cells.size ≤ v.links.size
  tree : (v.root=0 ∧ v.nodes.size=0 ∧ v.n=0) ∨ ∃ t h, Placed v t h

theorem Indexed.valid (g : Indexed v) : Valid v := by
  rcases g.tree with z|⟨_,_,s⟩
  · exact .inl z
  exact s.valid

theorem Placed.positive (s : Placed v t h) (live : 0<v.n) : 0<v.cell t.addr := by
  by_cases on : h=0
  · subst h
    obtain ⟨r,eq,b⟩ := s.root.live.unpack
    have len : t.slots=r.slots := congrArg Part.slots eq
    change 0 < v.nodes.map t.addr
    rw [b.hdr.count,←b.kids.leaf.2,←len,s.length]
    exact live
  exact s.root.branch on

/-- All page changes are confined to the input tree. Every
    recycled page points to the following page or the old head. -/
def Custody (v out : Arena) := ∃ (s t : Part) (h d : Nat) (fresh : List Nat),
  Placed v s h ∧ Placed out t d ∧ (d=h ∨ d+1=h) ∧
  Recycled v.nodes out.nodes s.pages t.pages fresh v.freeNode.toNat out.freeNode.toNat

structure Taken (v out : Arena) (i : Nat) : Prop where
  live : i<v.n
  store : out.toStore=v.toStore.erase i live
  links : out.links=v.links.write (v.slot i) v.free.toNat
  free : out.free.toNat=v.slot i+1
  top : out.top=v.top
  topNode : out.topNode=v.topNode
  tree : Indexed out
  pages : Custody v out

def update (v : Arena) (i : Nat) (live : i<v.n) (u : Indices) (width : u.size<UInt64.size)
    (addr head : Nat) : Arena :=
  ⟨v.toStore.erase i live,u,v.links.write (v.slot i) v.free.toNat,addr,
    v.topNode,head.toUInt64,v.top,(v.slot i+1).toUInt64,width⟩

theorem take (s : Placed v a h) (space : v.cells.size ≤ v.links.size) (live : i<v.n)
    (red : Reduced v.nodes w (h+1) a b v.freeNode.toNat f old)
    (gone : Removed a.slots b.slots i slot) (reset : Shrink.Reset w u b c h d f head more)
    (width : u.size < UInt64.size) : Taken v (update v i live u width c.addr head) i := by
  let out := update v i live u width c.addr head
  have full := red.custody.trans reset.custody s.root.distinct
  have natural := full.free_.fit (UInt64.toNat_lt _) width
  have head_ : out.freeNode.toNat=head := UInt64.toNat_ofNat_of_lt' natural
  have next : v.slot i+1 < UInt64.size := by have := v.inside live;have := v.width;omega
  rw [←reset.order] at gone
  have data := (s.keys.remove gone live).2
  have len : c.slots.length=out.n := by
    have := gone.size
    have := s.length
    change c.slots.length=v.n-1
    omega
  have placed : Placed out c d := ⟨reset.tree,rfl,len,data⟩
  have room : out.cells.size ≤ out.links.size := by simpa [out,update,Store.erase] using space
  change Taken v out i
  refine ⟨live,rfl,rfl,UInt64.toNat_ofNat_of_lt' next,rfl,rfl,⟨room,.inr ⟨c,d,placed⟩⟩,
    a,c,h,d,more++old,s,placed,reset.depth,?_⟩
  rw [head_];exact full

end ViveProofs.Libraries.BTree.Pages
