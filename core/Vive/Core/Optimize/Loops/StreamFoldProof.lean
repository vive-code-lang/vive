-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE

/-! Bit masks, view bounds and the arithmetic order of a group of independent folds. -/
namespace Vive.Core.Loops.StreamFold

/-- If every exponent bit is present, the filter leaves its operand
    unchanged. This includes both infinities and every NaN encoding. -/
theorem special_passes_mask (raw mask limit exponent : UInt64)
    (special : raw &&& exponent = exponent) (bound : limit ≤ mask &&& exponent) :
    limit ≤ raw &&& mask := by
  rw [← special, ← UInt64.and_assoc, UInt64.and_comm mask raw] at bound
  exact UInt64.le_trans bound UInt64.and_le_left

theorem cleared_fits (raw mask cap : UInt64) (fits : raw ≤ cap) :
    raw &&& mask ≤ cap := UInt64.le_trans UInt64.and_le_left fits

theorem masked_selection (raw keep : UInt64) (clear : Bool) :
    raw &&& ((if clear then 0 else ~~~(0 : UInt64)) ||| keep) =
      (if clear then raw &&& keep else raw) := by cases clear <;> simp

/-- Every complete sample group is inside each fitted input view. -/
theorem group_fits {first count stop bytes size : Nat} (size_pos : 0 < size)
    (fits : stop ≤ bytes / size) (group : first + count ≤ stop) :
    first * size + count * size ≤ bytes := by
  rw [← Nat.add_mul]
  exact (Nat.le_div_iff_mul_le size_pos).mp (Nat.le_trans group fits)

theorem offset_group_fits {offset first count stop bytes size : Nat} (size_pos : 0 < size)
    (start : offset ≤ bytes) (fits : stop ≤ (bytes - offset) / size) (group : first + count ≤ stop) :
    offset + first * size + count * size ≤ bytes := by
  have h := group_fits size_pos fits group
  omega

/-- Projecting a vector fold gives the original sequence of binary updates
    in one carried slot. No algebraic law on the operator is required. -/
theorem lane_order {α β : Type} (update : α → β → α) (columns : List (Nat → β)) (seed : Nat → α) (i : Nat) :
    (columns.foldl (fun acc col j => update (acc j) (col j)) seed) i =
      columns.foldl (fun acc col => update acc (col i)) (seed i) := by
  induction columns generalizing seed with
  | nil => rfl
  | cons col tail ih => exact ih (fun j => update (seed j) (col j))

/-- A run of complete positive-zero samples leaves a positive-zero seed
    unchanged. The first uncovered column starts the ordinary fold. -/
theorem positive_zero_prefix (p : IEEE.Precision) (n : Nat) (rest : List (IEEE.Raw p)) :
    ((List.replicate n (IEEE.zero p false)) ++ rest).foldl (IEEE.add p) (IEEE.zero p false) =
      rest.foldl (IEEE.add p) (IEEE.zero p false) := by
  have neutral : IEEE.add p (IEEE.zero p false) (IEEE.zero p false) = IEEE.zero p false := by
    cases p <;> decide
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, neutral, ih]

end Vive.Core.Loops.StreamFold
