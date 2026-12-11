-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Range.Restoration

/-! Positional transfer between a caller and a no-window callee. -/
namespace Vive.Core.Reference.SlotTransfer
open Analysis.ListCounts (Last)
variable {s : Slots} {i j : Nat}

theorem actuals_slot {xs : List Nat} (pos : xs[j]? = some i) (inside : i < s.size) :
    (gatherArgs s xs)[j]? = s[i]? := by
  rw [Range.gather_actual pos,getElem!_pos s i inside,getElem?_pos s i inside]

theorem entered_slot {xs : List Nat} {q : CheckedProc} (pos : xs[j]? = some i) (inside : i < s.size) :
    (entrySlots q (gatherArgs s xs))[j]? = s[i]? := by
  rw [entrySlots,Array.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp pos).1)]
  exact actuals_slot pos inside

/-- Complete a call from its original caller frame and the returned formals. -/
def restored (s : Slots) (xs : List Nat) (out : Slots) := restoreArgs (moveArgs s xs) xs out

@[simp] theorem restored_size (s : Slots) (xs : List Nat) (out : Slots) :
    (restored s xs out).size = s.size := by rw [restored,restoreArgs_size,moveArgs_size]

theorem restored_at (last : Last xs i j) (inside : i < s.size) :
    (restored s xs out)[i]? = some out[j]! := by
  rw [restored,Range.restore_moved,Range.restore_at last inside]

theorem restored_value (s out : Slots) (xs : List Nat) (last : Last xs i j) (inside : i < s.size) :
    (restored s xs out)[i]! = out[j]! := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,restored_at last inside]
  rfl

theorem outside (unpassed : i ∉ xs) : (restored s xs out)[i]? = s[i]? := Range.call_other _ _ _ _ unpassed

theorem restored_other (s out : Slots) (xs : List Nat) (away : i ∉ xs) :
    (restored s xs out)[i]! = s[i]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,outside away]

/-- Actuals can repeat. Reference restores their positions in order,
    so a caller slot receives its last corresponding formal. -/
theorem received {xs : List Nat} {out : Slots} (present : i ∈ xs) (inside : i < s.size) :
    ∃ j : Nat, xs[j]? = some i ∧ (j < out.size → (restored s xs out)[i]? = out[j]?) := by
  obtain ⟨j,last⟩ := Last.exists_of_mem present
  refine ⟨j,last.1,fun room => ?_⟩
  rw [restored_at last inside,getElem!_pos out j room,getElem?_pos out j room]

theorem returns_to {xs : List Nat} {out : Slots} (once : xs.count i = 1)
    (pos : xs[j]? = some i) (inside : i < s.size) (room : j < out.size) :
    (restored s xs out)[i]? = out[j]? := by
  rw [restored_at (Last.of_once once pos) inside,getElem!_pos out j room,getElem?_pos out j room]

end Vive.Core.Reference.SlotTransfer
