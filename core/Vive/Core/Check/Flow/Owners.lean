-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Masks

/-! The declared destruction order contains each owning home exactly
    once, including when place addresses determine its position. -/

namespace Vive.Core.Check

private def owner (s : Slot × Nat) := if s.1.ty.owns then some s.2 else none

private theorem owner_perm (d : Proc) (slots : Array Slot) :
    (ownerOrder d slots).Perm (d.slots.zipIdx.reverse.filterMap owner) := by
  unfold ownerOrder
  split <;> first | exact .refl _ | exact List.mergeSort_perm _ _

theorem ownerOrder_mem (d : Proc) (slots : Array Slot) (i : Nat) :
    i ∈ ownerOrder d slots ↔ ∃ s, d.slots[i]? = some s ∧ s.ty.owns := by
  rw [(owner_perm _ _).mem_iff]
  simp [owner,List.mem_zipIdx_iff_getElem?]

theorem ownerOrder_distinct (d : Proc) (slots : Array Slot) : (ownerOrder d slots).Nodup := by
  apply (owner_perm _ _).nodup_iff.mpr
  have numbered : (d.slots.zipIdx.reverse.map Prod.snd).Nodup := by
    rw [List.map_reverse,List.zipIdx_map_snd]
    exact (List.reverse_perm _).nodup_iff.mpr (List.nodup_range' 1)
  unfold List.Nodup
  apply List.pairwise_filterMap.mpr
  refine (List.pairwise_map.mp numbered).imp ?_
  intro a b different x ha y hb
  simp [owner] at ha hb
  omega

namespace Flow

theorem report_size (d : Proc) (rows : Array (Option Snapshot)) : (report d rows).2.1.size = rows.size := by
  simp [report]

theorem report_mask {pc : Nat} {snap : Snapshot} (hit : rows[pc]? = some (some snap)) : (report d rows).2.1[pc]? = some snap.occupied := by
  simp [report,hit]

theorem report_cleanup (hit : rows[pc]? = some (some snap)) :
    (report d rows).1.at? pc = some ((ownerOrder d d.slots.toArray).filter
      (if d.slots.toArray.any (·.placeHome.isSome) then snap.cleanup else snap.occupied).contains) := by
  simp only [report,Cleanup.at?_masks]
  split <;> simp [hit]

end Flow
end Vive.Core.Check
