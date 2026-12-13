-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Backing
import Vive.Core.Reference.OctetLifetime.Ledger

namespace Vive.Core.Reference.OctetLifetime
variable {m n : Memory}

theorem occupied (same : Backing.Extents m n) : (store n).extent = (store m).extent := by
  funext i
  by_cases bound : i < m.regions.size
  · have other : i < n.regions.size := by rwa [same.count]
    have eq : n.regions[i]!.size = m.regions[i]!.size := same.extent (.stored i)
    rw [getElem!_pos n.regions i other,getElem!_pos m.regions i bound] at eq
    simp [Store.extent,Store.read,store,bound,other,same.vacant]
    split <;> simp [eq]
  · have other : n.regions.size ≤ i := by rw [same.count]; omega
    simp [Store.extent,Store.outside (s := store m) (Nat.le_of_not_gt bound),Store.outside (s := store n) other]

theorem Inventory.preserve (h : Inventory base m leases) (same : Backing.Extents m n) : Inventory base n leases := by
  have packed := h.packed
  have packed' : (store n).Packed := by
    obtain ⟨bounds,last⟩ := packed
    constructor
    · simpa [Store.Bounded,store,same.vacant,same.count] using bounds
    · simpa [store,same.vacant,same.count] using last
  refine ⟨packed',?_⟩
  rw [←h.accounts]
  funext r len
  simp [stock,occupied same]

end Vive.Core.Reference.OctetLifetime
