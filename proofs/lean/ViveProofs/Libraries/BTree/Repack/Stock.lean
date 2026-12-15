-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Built
import ViveProofs.Libraries.BTree.Insert.Index

namespace ViveProofs.Libraries.BTree.Repack

open Pages

theorem Inventory.pool (g : Inventory pages 20 stop) (size : w.size<UInt64.size) (top : stop≤w.size) :
    Pool w pages ⟨stop,0,[]⟩ := by
  have count := g.count
  refine ⟨size,top,by simp only [List.length_nil];omega,?_,by simpa using g.distinct,.nil⟩
  intro j hit
  have pos := g.area j (by simpa using hit)
  exact ⟨⟨by omega,pos.2.2,by omega⟩,by change j<stop;omega⟩

/-- Repacking discards the old spare-page stack. Every allocated
    page below the new high water mark belongs to the new tree. -/
theorem Built.stock (built : Built v.toStore w 20 40 0 v.n h v.nodes stop)
    (root : v.root=20) (top : v.topNode=stop.toUInt64) (free : v.freeNode=0)
    (reserve : 20*(v.cells.size/4+3)≤v.nodes.size) :
    ∃ t, Insert.Stock v t h ⟨stop,0,[]⟩ := by
  have bound := built.bound
  simp only [credit,↓reduceIte] at bound
  have length := v.length
  obtain ⟨r,f⟩ := built.layout
  have b := f.block v.nodes rfl (fun _ _ => rfl)
  have all_ := (Inventory.one (by decide : 20%20=0)).append f.nodes
  have pool : Pool v.nodes (r.part 20).pages ⟨stop,0,[]⟩ := all_.pool v.words (by omega)
  have pos : h ≠ 0 → 0 < v.nodes.map 20 := by rw [b.hdr.count];exact f.branch
  exact ⟨r.part 20,⟨⟨b.live,pos,pool.distinct⟩,root.symm,f.length,f.keys⟩,pool,reserve,top,free⟩

end ViveProofs.Libraries.BTree.Repack
