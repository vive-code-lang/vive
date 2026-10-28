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
  cases c using Compaction.casesUnread with
  | mk k holes unread => cases unread <;> rfl

theorem back_step (kept : Array α) (c : Compaction α) :
    (withKept kept c).nextBack = c.nextBack.map (fun (x, d) => (x, withKept kept d)) := by
  cases c with
  | mk k holes u => cases h : u.unsnoc <;> simp [withKept, Compaction.nextBack, h]

theorem recover_survivors (before tail : List α) (holes : Nat) :
    (Compaction.mk (before ++ tail).toArray holes ([] : List α)).close = some (before ++ tail).toArray := by
  simp [Compaction.close, Compaction.finish, Compaction.contents]

/-- A cursor opened before the interval has no holes. It can yield the
    first selected owner or recover the unchanged vector before a rotation. -/
theorem open_in_place (before selected tail : List α) :
    Compaction.startAt (before ++ (selected ++ tail)).toArray before.length =
      ⟨before.toArray, 0, selected ++ tail⟩ := by
  simp [Compaction.startAt]

theorem close_unvisited (before selected tail : List α) :
    (Compaction.mk before.toArray 0 (selected ++ tail)).close =
      some (before ++ (selected ++ tail)).toArray := by
  simp [Compaction.close, Compaction.finish, Compaction.contents]

private def takeFront (c : Compaction α) : Nat → Option (List α × Compaction α)
  | 0 => some ([], c)
  | n + 1 => do
    let (x, next) ← c.next
    let (xs, result) ← takeFront next n
    return (x :: xs, result)

/-- Closing an unvisited range takes precisely its selected prefix, including
    a singleton selected from either end. The outside tail stays unread. -/
theorem take_selected (before selected tail : List α) (holes : Nat) :
    takeFront ⟨before.toArray, holes, selected ++ tail⟩ selected.length =
      some (selected, ⟨before.toArray, holes + selected.length, tail⟩) := by
  induction selected generalizing holes with
  | nil => simp [takeFront]
  | cons x xs ih =>
    simp [takeFront, Compaction.next, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem recover_in_place (before tail : List α) (holes : Nat) :
    (Compaction.mk before.toArray holes tail).finishLoop tail.length =
      some (before ++ tail).toArray := by
  simpa [Compaction.finish, Compaction.contents] using
    Compaction.finishLoop_contents (Compaction.mk before.toArray holes tail)

theorem checked_position (size first last : UInt64) (lo : first ≤ last) (hi : last ≤ size) :
    size - (size - last) = last ∧ last - (last - first) = first := by
  have loN := UInt64.le_iff_toNat_le.mp lo
  have hiN := UInt64.le_iff_toNat_le.mp hi
  have Δ := UInt64.toNat_sub_of_le last first lo
  have τ := UInt64.toNat_sub_of_le size last hi
  have bound₀ : size - last ≤ size := UInt64.le_iff_toNat_le.mpr (by omega)
  have bound₁ : last - first ≤ last := UInt64.le_iff_toNat_le.mpr (by omega)
  constructor <;> apply UInt64.toNat_inj.mp
  · rw [UInt64.toNat_sub_of_le _ _ bound₀, τ]
    omega
  · rw [UInt64.toNat_sub_of_le _ _ bound₁, Δ]
    omega

end Vive.Std.VectorDrain
