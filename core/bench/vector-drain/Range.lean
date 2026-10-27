import Vive.Values.Compaction

namespace Vive.Std.VectorDrain
open Vive.Values

/-- The three interval reversals put the untouched tail before the selection.
    Both retain their original internal order. -/
theorem rotate_for_drain (before selected tail : List α) :
    before ++ (selected.reverse ++ tail.reverse).reverse = before ++ tail ++ selected := by
  simp [List.reverse_append, List.append_assoc]

/-- The checked machine-word index is the total length of both survivor
    intervals. Neither subtraction wraps for valid bounds. -/
theorem kept_index (size first last : UInt64) (lo : first ≤ last) (hi : last ≤ size) :
    (size - (last - first)).toNat = first.toNat + (size.toNat - last.toNat) := by
  have loN := UInt64.le_iff_toNat_le.mp lo
  have hiN := UInt64.le_iff_toNat_le.mp hi
  have delta := UInt64.toNat_sub_of_le last first lo
  have bound : last - first ≤ size := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.toNat_sub_of_le _ _ bound, delta]
  omega

theorem open_selected (before selected tail : List α) :
    Compaction.startAt ((before ++ tail) ++ selected).toArray (before ++ tail).length =
      ⟨(before ++ tail).toArray, 0, selected⟩ := by
  suffices ∀ survivors : List α, Compaction.startAt (survivors ++ selected).toArray survivors.length =
      ⟨survivors.toArray, 0, selected⟩ from this (before ++ tail)
  intro survivors
  simp [Compaction.startAt]

/-- Replacing an iterator's kept prefix leaves both its yielded value and the
    order of the unread interval unchanged at either end. -/
private def withKept (kept : Array α) (c : Compaction α) := { c with kept }

theorem front_step (kept : Array α) (c : Compaction α) :
    (withKept kept c).next = c.next.map (fun (x, d) => (x, withKept kept d)) := by
  cases c with
  | mk k holes unread => cases unread <;> rfl

theorem back_step (kept : Array α) (c : Compaction α) :
    (withKept kept c).nextBack = c.nextBack.map (fun (x, d) => (x, withKept kept d)) := by
  rcases c with ⟨k, holes, unread⟩
  cases last : unread.getLast? <;> simp [withKept, Compaction.nextBack, last]

theorem recover_survivors (before tail : List α) (holes : Nat) :
    (Compaction.mk (before ++ tail).toArray holes []).close = some (before ++ tail).toArray := by
  simp [Compaction.close, Compaction.finish, Compaction.contents]

end Vive.Std.VectorDrain
