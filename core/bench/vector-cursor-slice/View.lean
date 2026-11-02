import Vive.Core.Span
import Vive.Core.Compaction
import Vive.Core.Reference.Operations

namespace Vive.Std.VectorCursorSlice
open Vive.Core Vive.Core.Reference

/-- The native prefix offset can be added without wrapping once the relative
    start check passes, including at exhaustion. -/
theorem absolute_start (len read start : UInt64) (live : read ≤ len)
    (within : start ≤ len - read) :
    (read + start).toNat = read.toNat + start.toNat ∧ read.toNat + start.toNat ≤ len.toNat := by
  have h := UInt64.le_iff_toNat_le.mp within
  rw [UInt64.toNat_sub_of_le _ _ live] at h
  have r := UInt64.le_iff_toNat_le.mp live
  have bound : read.toNat + start.toNat ≤ len.toNat := by omega
  have exactSize := len.toNat_lt
  constructor
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
    omega
  · exact bound

/-- Checking the remaining absolute capacity admits exactly the requested
    relative interval. The first test protects the pointer offset as well. -/
theorem fits_unread (len read start count : UInt64) (live : read ≤ len) :
    (start ≤ len - read ∧ count ≤ len - (read + start)) ↔
      start.toNat + count.toNat ≤ len.toNat - read.toNat := by
  have base := UInt64.le_iff_toNat_le.mp live
  have remaining := UInt64.toNat_sub_of_le _ _ live
  constructor
  · rintro ⟨lo, hi⟩
    obtain ⟨offset, bound⟩ := absolute_start len read start live lo
    have valid : read + start ≤ len := UInt64.le_iff_toNat_le.mpr (by omega)
    have extent := UInt64.le_iff_toNat_le.mp hi
    rw [UInt64.toNat_sub_of_le _ _ valid, offset] at extent
    have lower := UInt64.le_iff_toNat_le.mp lo
    rw [remaining] at lower
    omega
  · intro fits
    have lo : start ≤ len - read := UInt64.le_iff_toNat_le.mpr (by omega)
    obtain ⟨offset, bound⟩ := absolute_start len read start live lo
    have valid : read + start ≤ len := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨lo, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ valid, offset]
    omega

private def frame (shared : Bool) (cap : Nat) (c : Compaction Value) : Slots :=
  let raw := Value.compact cap c
  #[some (if shared then .reference raw else raw), none]

/-- Reading either cursor form returns the size of the unread interval and
    preserves the cursor, outstanding owners and allocator state. -/
theorem unread_length (shared : Bool) (cap : Nat) (c : Compaction Value) (mem : Memory) :
    runOp policy (frame shared cap c) mem (.len 1 0) =
      .ok ⟨true, (frame shared cap c).set! 1 (some (.word c.unread.length.toUInt64)), mem⟩ := by
  rw [← Compaction.pending_size]
  cases shared <;> rfl

/-- On the actual Reference operation both source forms project precisely the
    unread sequence. A refusal returns the complete original frame. -/
theorem project_frame (shared : Bool) (cap : Nat) (c : Compaction Value)
    (start count : UInt64) (mem : Memory) :
    runOp policy (frame shared cap c) mem (.openSlice 1 0 (.lit start) (.lit count)) =
      match Span.project c.unread.toArray.toSubarray start.toNat count.toNat with
      | some view => .ok ⟨true, (frame shared cap c).set! 1
          (some (.slice view.array view.start view.stop)), mem⟩
      | none => .ok ⟨false, frame shared cap c, mem⟩ := by
  cases shared <;> dsimp [frame, runOp, liveAt, readArg]
  all_goals cases h : Span.project c.unread.toArray.toSubarray start.toNat count.toNat <;>
    simp [h, bind, Except.bind, pure, Except.pure]

private theorem full_read (xs : Array α) (i : Nat) : xs.toSubarray[i]? = xs[i]? := by
  have whole : xs.toSubarray = (⟨xs, 0, xs.size, Nat.zero_le _, Nat.le_refl _⟩ : Subarray α) := by
    simp [Array.toSubarray]
  rw [whole]
  by_cases h : i < xs.size
  · rw [getElem?_pos _ _ (by simpa [Subarray.size] using h), getElem?_pos xs _ h]
    change some (xs[0+i]'(by omega)) = some xs[i]
    simp
  · rw [getElem?_neg _ _ (by simpa [Subarray.size] using h), getElem?_neg xs _ h]

/-- A projected element is the corresponding unread owner, including after a
    kept prefix, holes, or back withdrawals. -/
theorem read_unread {c : Compaction α} {view : Subarray α}
    (opened : Span.project c.unread.toArray.toSubarray start count = some view) (i : Nat) :
    view[i]? = if i < count then c.unread[start + i]? else none := by
  rw [Span.read_project opened, full_read, List.getElem?_toArray]

end Vive.Std.VectorCursorSlice
