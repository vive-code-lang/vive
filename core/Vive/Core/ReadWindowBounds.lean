import Vive.Core.Optimize.ReadWindows
import Vive.Core.WordInputs

namespace Vive.Core.ReadWindows
open Reference

/-- A checked element of the shared window is the element at the original
    wrapping cursor. This applies to byte and word arrays alike. -/
theorem window_element (xs : Array α) (start len : UInt64) (width offset : Nat)
    (extent : len.toNat = xs.size) (full : start.toNat+width ≤ len.toNat) (inside : offset < width) :
    (xs.extract start.toNat (start.toNat+width))[offset]? = xs[(start+offset.toUInt64).toNat]? := by
  rw [cursor_offset start len width offset full inside, Array.getElem?_extract]
  have covered : start.toNat+width ≤ xs.size := extent ▸ full
  have member : offset < min (start.toNat+width) xs.size - start.toNat := by
    rw [Nat.min_eq_left covered]
    omega
  simp [member]

/-- Rebasing a byte view preserves the reference load for every byte order and width. -/
theorem window_layout (view : ByteView) (mem : Memory) (start offset : Nat) (layout : ByteLayout) :
    ({ view with start := view.start+start } : ByteView).wordAt mem offset layout =
      view.wordAt mem (start+offset) layout := by
  simp [ByteView.wordAt,Nat.add_assoc]

/-- Intervening instructions admitted by the footprint test preserve the
    tracked view and cursor on both edges, including a callee's refusal. -/
theorem untouched_step (source : proc.code[pc]? = some (.step op yes no))
    (kept : ScalarInputs.untouched slot op = true)
    (edge : Reference.RawStep proc policy pc before dst after) : after[slot]? = before[slot]? := by
  cases edge with
  | jump actual => simp [source] at actual
  | scheduled site event =>
    rw [source] at site; cases site
    cases event <;> contradiction
  | denied | windowRefused => rfl
  | op actual executed =>
    rw [source] at actual
    cases actual
    obtain ⟨changed,known,outside⟩ := WordInputs.untouched_on_edge kept _
    exact Range.reference_writes executed known slot outside
  | call actual _ returned =>
    rw [source] at actual
    cases actual
    apply Range.call_other
    simpa [ScalarInputs.untouched,Range.writtenSlots,List.contains_iff_mem] using kept

end Vive.Core.ReadWindows
