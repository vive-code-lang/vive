-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Row
import ViveProofs.Libraries.BTree.Insert.Leaf.Bindings

namespace ViveProofs.Libraries.BTree.Insert

open Pages
open Resident.Stable (Indices)
variable {free : Pages.Supply} {w u : Indices} {s t : Part}

theorem Hole.room (g : Hole w a i h s j) : Extent w a ∧ i≤w.map a ∧ w.map a<9 := by
  induction g with
  | leaf b low room => exact ⟨b.hdr.toExtent,b.hdr.count ▸ low,b.hdr.count ▸ room⟩
  | down _ _ next => exact next

theorem Leaf.Added.growth (g : Added w u h s t i k) (pool : Pool w (outside++s.pages) free) :
    Expansion w u outside s.pages t.pages free := by
  have e := g.edit
  rw [g.pages] at e ⊢
  exact ⟨fun _ hit => hit,e,pool.moved (e.enlarge (fun _ hit => List.mem_append_right _ hit))⟩

/-- Reattach the changed leaf and its ancestors at the same
    addresses. Every separator outside the hole survives. -/
theorem Hole.insert (g : Hole w a i h s j) (f : Leaf.Filled w u a i k) (pool : Pool w (outside++s.pages) free) :
    ∃ z, Leaf.Added w u h s z j k := by
  induction g generalizing outside with
  | leaf b low room => exact Leaf.addKey b low room f
  | @down node height old rank c b _ ih =>
    have more := pool.reorder (reorder outside node c old)
    obtain ⟨t,g⟩ := ih more
    have ready : Ready u height t :=
      ⟨g.live,fun on => Nat.le_trans (((c.family.mp b.kids).2.1 0 (by omega)).2 on) g.count⟩
    obtain ⟨p,edit⟩ := enclose b (g.growth more) g.addr ready
    let z := wrap node c t
    have count : w.map node ≤ u.map node := by rw [b.hdr.count,p.hdr.count];simp [Row.count]
    have pages : z.pages=(wrap node c old).pages := by simp [z,wrap,Row.part,Row.pages,g.pages]
    exact ⟨z,p.live,rfl,count,pages,c.removed g.slots,edit.edit⟩

namespace Leaf

theorem Added.stock {v : Arena} (g : Added v.nodes u (h+1) s t i (pick v)) (init : Stock v s h supply_)
    (cut : Cut v.toStore k i) (space : Space v) :
    Stock (updated v u width k val i cut space) t h supply_ := by
  have len := g.slots.size.2
  rw [init.length] at len
  have e := g.growth (outside:=[]) init.pool
  have root : Root u t h := ⟨g.live,fun on => Nat.lt_of_lt_of_le (init.root.branch on) g.count,e.unique⟩
  have room : 20*((store v k val i cut space).cells.size/4+3) ≤ u.size := by
    rw [g.edit.size];simpa [store] using init.reserved
  exact ⟨⟨root,g.addr.trans init.addr,len.symm,bindSlots init.keys g.slots cut space⟩,e.pool,room,init.top,init.free⟩

end Leaf
end ViveProofs.Libraries.BTree.Insert
