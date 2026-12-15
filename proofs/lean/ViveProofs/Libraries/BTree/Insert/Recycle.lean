-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Agreement
import ViveProofs.Libraries.BTree.Pages.Missed
import ViveProofs.Libraries.BTree.Insert.Available

namespace ViveProofs.Libraries.BTree

namespace Pages

theorem Pool.recycle {fresh : List Nat} (p : Pool w xs s) (r : Recycled w u xs ys fresh s.head f) :
    Pool u ys ⟨s.top,f,fresh++s.spare⟩ := by
  have old := p.moved r.edit
  have order := r.pages.trans List.perm_append_comm
  have perm : (xs++s.spare).Perm (ys++(fresh++s.spare)) := by
    rw [←List.append_assoc]
    exact List.Perm.append_right _ order
  have len := order.length_eq
  refine ⟨old.width,old.capacity,?_,fun a hit => old.area a (perm.mem_iff.mpr hit),
    perm.nodup_iff.mp old.unique,old.chain.push r.free_⟩
  simp only [List.length_append] at len ⊢
  have := p.count
  omega

end Pages

namespace Insert

open Pages
variable {v u : Arena}

theorem Stock.recycle (g : Stock v t h s) (keep : Custody v u) (same : u.topNode=v.topNode)
    (size : u.cells.size=v.cells.size) : ∃ z d pool, Stock u z d pool := by
  obtain ⟨a,z,k,d,fresh,init,done,_,change⟩ := keep
  have pages := init.agree g.toPlaced
  have old : v.freeNode.toNat=s.head := by rw [g.free,UInt64.toNat_ofNat_of_lt' g.pool.head]
  rw [pages,old] at change
  let pool : Supply := ⟨s.top,u.freeNode.toNat,fresh++s.spare⟩
  have room : 20*(u.cells.size/4+3) ≤ u.nodes.size := by rw [change.edit.size,size];exact g.reserved
  exact ⟨z,d,pool,done,g.pool.recycle change,room,same.trans g.top,UInt64.ofNat_toNat.symm⟩

theorem Available.stock (x : Available v) (s : Placed v t h) : ∃ t' h' free, Stock v t' h' free := by
  rcases x.index with zero|rest
  · have := (s.root.live.addr (by omega)).1.positive
    have := s.addr
    have := zero.root
    omega
  exact rest

theorem Available.missed (x : Available v) (g : Missed v u) : Available u := by
  rcases g.pages with rfl|edit
  · exact x
  have keep := edit
  obtain ⟨_,_,_,_,_,init,_⟩ := keep
  obtain ⟨_,_,_,stock⟩ := x.stock init
  obtain ⟨holes,ok⟩ := x.slots
  have slots : SlotsReady u holes := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ok
    constructor <;> (try simp only [g.store,g.links,g.top,g.free]) <;> assumption
  exact ⟨⟨holes,slots⟩,.inr (stock.recycle edit g.topNode (by rw [g.store]))⟩

end Insert
end ViveProofs.Libraries.BTree
