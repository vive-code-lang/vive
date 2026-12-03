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

private theorem numbered (xs : List Slot) (n : Nat) :
    (xs.zipIdx n).Pairwise (fun a b => a.2 ≠ b.2) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.pairwise_cons]
    refine ⟨fun a h => ?_,ih _⟩
    have lt := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp h).1
    omega

theorem ownerOrder_distinct (d : Proc) (slots : Array Slot) : (ownerOrder d slots).Nodup := by
  apply (owner_perm _ _).nodup_iff.mpr
  have backward : d.slots.zipIdx.reverse.Pairwise (fun a b => a.2 ≠ b.2) := by
    rw [List.pairwise_reverse]
    exact (numbered d.slots 0).imp (fun h => Ne.symm h)
  unfold List.Nodup
  apply List.pairwise_filterMap.mpr
  refine backward.imp ?_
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
