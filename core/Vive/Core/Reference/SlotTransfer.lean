-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Range.Restoration

/-! Positional transfer between a caller and a no-window callee. -/
namespace Vive.Core.Reference.SlotTransfer
variable {s : Slots} {i j : Nat}

theorem actuals_slot {xs : List Nat} (pos : xs[j]? = some i) (inside : i < s.size) :
    (gatherArgs s xs)[j]? = s[i]? := by
  rw [Range.gather_actual pos,getElem!_pos s i inside,getElem?_pos s i inside]

theorem entered_slot {xs : List Nat} {q : CheckedProc} (pos : xs[j]? = some i) (inside : i < s.size) :
    (entrySlots q (gatherArgs s xs))[j]? = s[i]? := by
  rw [entrySlots,Array.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp pos).1)]
  exact actuals_slot pos inside

def restored (s : Slots) (xs : List Nat) (out : Slots) := restoreArgs (moveArgs s xs) xs out

theorem outside (unpassed : i ∉ xs) : (restored s xs out)[i]? = s[i]? := Range.call_other _ _ _ _ unpassed

/-- Actuals can repeat. Reference restores their positions in order,
    so a caller slot receives its last corresponding formal. -/
theorem received {xs : List Nat} {out : Slots} (present : i ∈ xs) (inside : i < s.size) :
    ∃ j : Nat, xs[j]? = some i ∧ (j < out.size → (restored s xs out)[i]? = out[j]?) := by
  obtain ⟨front,later,rfl,absent⟩ := Analysis.ListCounts.last_position present
  refine ⟨front.length,by simp,fun room => ?_⟩
  rw [restored,Range.restore_moved,Range.restore_last_actual _ _ _ _ _ inside absent]
  rw [getElem!_pos out _ room,getElem?_pos out _ room]

theorem returns_to {xs : List Nat} {out : Slots} (once : xs.count i = 1)
    (pos : xs[j]? = some i) (inside : i < s.size) (room : j < out.size) :
    (restored s xs out)[i]? = out[j]? := by
  rw [restored,Range.restore_moved,Range.restore_at pos (Analysis.ListCounts.only_at once pos).2 inside,
    getElem!_pos out j room,getElem?_pos out j room]

end Vive.Core.Reference.SlotTransfer
