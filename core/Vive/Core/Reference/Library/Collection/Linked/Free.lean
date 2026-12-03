-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Directory
import Vive.Core.Reference.Library.Collection.Linked.Removal

/-! Removing a live node pushes its vacated handle onto the free
    chain, preserving the high-water mark and all prior free links. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Arena
variable {a : Arena} {l r : List Node} {ks : Pool} {n : Node}
@[simp] theorem release_size (a : Arena) (n) : (a.release n).links.size=a.links.size := by
  simp [release,erase,set,directory]
@[simp] theorem release_rows (a : Arena) (n) : (a.release n).rows=a.rows.set! (slot n.id) none := by
  simp [release,erase,set,directory,write]
@[simp] theorem release_cap (a : Arena) (n) : (a.release n).cap=a.cap := by simp [cap]
@[simp] theorem directory_ (a : Arena) (n) : (a.release n).top=a.top := rfl
theorem at_free (h : a.At p n q) : (a.release n).near n.id false=some a.vacant := by
  rw [expose h]
  change ((a.connect p q).write n.id false _).near n.id false=_
  exact stored (h.fits.same (link_size a p q)).front _
theorem gets (h : Resident a n) : (a.release n).spare n.id := by
  unfold spare; rw [release_rows]; exact empty_ h
theorem vacant_ (h : a.Managed (l++n::r) ks) : (a.release n).pool (n.id::ks) := by
  obtain ⟨left,focus,right⟩ := (join _ _).mp h.active.chain
  refine ⟨⟨focus.valid,gets focus.item⟩,by rw [at_free focus,h.head],?_⟩
  have off : n.id∉ks := away h.active.chain (by simp [ids]) h.slots
  have all := pool_connect h.slots (last_away left h.slots) (first_away right h.slots)
  rw [expose focus]
  exact pool_directory (pool_set (pool_write all focus.valid.1 off _ _) focus.valid.1 off _) _ _
theorem freeing (h : a.Managed (l++n::r) ks) : (a.release n).Managed (l++r) (n.id::ks) := by
  have pos := position h.active.chain
  have pre : n.id.toNat≤a.top.toNat := h.ceiling _ (by simp [ids])
  have zero : n.id.toNat≠0 := fun x => pos.valid.1 (UInt64.toNat_inj.mp x)
  have count := h.count
  refine ⟨remove h.active,rfl,vacant_ h,List.nodup_cons.mpr ⟨away h.active.chain (by simp [ids]) h.slots,h.unique⟩,
    by rw [directory_,count]; simp; omega,?_,by simpa using h.capacity,by simpa using h.within,by simpa using h.extents,?_⟩
  · intro k v
    apply h.ceiling
    simp only [ids,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at v ⊢
    simpa only [or_assoc,or_comm,or_left_comm] using v
  · intro i p q
    rw [directory_] at p
    rw [release_cap] at q
    have diff : slot n.id≠i := by unfold slot; omega
    simpa [diff] using h.unused i p q
end Arena
end Linked

end Vive.Core.Reference.Library.Collection
