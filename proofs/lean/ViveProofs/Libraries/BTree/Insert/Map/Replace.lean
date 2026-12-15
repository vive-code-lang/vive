-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Available
import ViveProofs.Libraries.BTree.Entry.Replace.Shape

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Pages
variable {v : Arena} {i : Nat}

/-- A field update preserves the index and both free lists. -/
theorem Available.replace (state : Available v) (live : i<v.n) (val : Value) (ks : Entry.Replace.Keys v.toStore i) :
    Available (Entry.Replace.tree v i live val ks) := by
  let u := Entry.Replace.tree v i live val ks
  have size : u.cells.size=v.cells.size := by simp [u,Entry.Replace.tree,Entry.Replace.updated]
  obtain ⟨holes,old⟩ := state.slots
  have ready : SlotsReady u holes := by
    refine ⟨by rw [size];exact old.links,by rw [size];exact old.capacity,old.count,old.used,old.unique,?_,old.free,old.chain⟩
    intro j hit
    obtain ⟨low,nothing⟩ := old.empty j hit
    have ne : v.slot i ≠ j := by
      intro eq;rw [←eq,v.resident i live] at nothing;cases nothing
    exact ⟨low,by simpa [u,Entry.Replace.tree,Entry.Replace.updated,ne] using nothing⟩
  rcases state.index with blank|⟨t,h,s,start⟩
  · have := blank.length;omega
  have stock : Stock u t h s := ⟨⟨start.root,start.addr,start.length,⟨start.keys.bound,start.keys.at_⟩⟩,
    start.pool,by rw [size];exact start.reserved,start.top,start.free⟩
  exact ⟨⟨holes,ready⟩,.inr ⟨t,h,s,stock⟩⟩

end ViveProofs.Libraries.BTree.Insert
