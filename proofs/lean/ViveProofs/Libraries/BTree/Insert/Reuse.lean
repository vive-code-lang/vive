-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Recycle

namespace ViveProofs.Libraries.BTree.Insert

open Resident.Stable (Indices)
variable {v u : Arena}

theorem Chain.write {w : Indices} (old : Chain w holes) (off : a∉holes) : Chain (w.write a k) holes := by
  induction old with
  | nil => exact .nil
  | cons link _ tail =>
    simp only [List.mem_cons,not_or] at off
    exact .cons ((w.kept off.1).trans link) (tail off.2)

theorem SlotsReady.taken (ok : SlotsReady v holes) (r : Pages.Taken v u i) : SlotsReady u (v.slot i::holes) := by
  have inside := v.inside r.live
  have low := ok.used _ r.live
  have old := ok.count
  have live := r.live
  have n : u.n=v.n-1 := by rw [r.store];rfl
  have cells : u.cells=v.cells.set! (v.slot i) none := by rw [r.store];rfl
  have space : u.cells.size=v.cells.size := by simp [cells]
  have miss : v.slot i ∉ holes := by
    intro h
    have no := (ok.empty _ h).2
    rw [v.resident _ r.live] at no
    cases no
  refine ⟨r.tree.links,by rw [r.top,space];exact ok.capacity,by rw [r.top,n,List.length_cons];omega,
    ?_,List.nodup_cons.mpr ⟨miss,ok.unique⟩,?_,r.free,?_⟩
  · intro j small
    rw [n] at small
    rw [r.top,r.store]
    exact ok.used _ (Store.skip_lt live small)
  · intro j hit
    rw [r.top,cells]
    rcases List.mem_cons.mp hit with rfl|old
    · exact ⟨low,by simp [inside]⟩
    have different : v.slot i ≠ j := fun h => miss (h ▸ old)
    simpa [different] using ok.empty _ old
  rw [r.links]
  exact .cons ((v.links.at_write (Nat.lt_of_lt_of_le inside ok.links) (UInt64.toNat_lt _)).trans ok.free)
    (ok.chain.write miss)

/-- The slot freed by erasure and every recycled node can be
    reused by the next insertion. -/
theorem Available.taken (ready : Available v) (r : Pages.Taken v u i) : Available u := by
  obtain ⟨holes,slots⟩ := ready.slots
  obtain ⟨_,_,_,_,_,orig,_⟩ := r.pages
  obtain ⟨_,_,_,stock⟩ := ready.stock orig
  have cap : u.cells.size=v.cells.size := by simp [r.store,Store.erase]
  exact ⟨⟨_,slots.taken r⟩,.inr (stock.recycle r.pages r.topNode cap)⟩

end ViveProofs.Libraries.BTree.Insert
