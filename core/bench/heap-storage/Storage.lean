import Vive.Values.Reference.Operations

namespace Vive.Std.HeapStorage
open Vive.Values Vive.Values.Reference

/-- The live heap is an initialized prefix. Its full shared view borrows
    exactly those original values and preserves the source and memory. -/
theorem full_view (cells : Array Value) (n : UInt64) (length : n.toNat = cells.size) :
    runOp policy #[some (.reference (.buffer cap cells)), none] mem
      (.openSlice 1 0 (.lit 0) (.lit n)) =
      .ok ⟨true, #[some (.reference (.buffer cap cells)), some (.slice cells 0 cells.size)], mem⟩ := by
  simp [runOp, liveAt, readArg, Span.project, length, Array.toSubarray, Subarray.size,
        bind, Except.bind, pure, Except.pure]

/-- Indexing that view returns a reference to the same resident, including
    records and owners. It leaves the slice and allocator state untouched. -/
theorem borrow_resident (cells : Array Value) (i : UInt64) (v : Value)
    (atIndex : cells[i.toNat]? = some v) :
    runOp policy #[some (.slice cells 0 cells.size), none] mem (.borrowCell 1 0 (.lit i)) =
      .ok ⟨true, #[some (.slice cells 0 cells.size), some (.reference v)], mem⟩ := by
  have full : (cells.toSubarray 0 cells.size)[i.toNat]? = cells[i.toNat]? := by
    have whole : cells.toSubarray 0 cells.size =
        (⟨cells, 0, cells.size, Nat.zero_le _, Nat.le_refl _⟩ : Subarray Value) := by
      simp [Array.toSubarray]
    rw [whole]
    by_cases h : i.toNat < cells.size
    · rw [getElem?_pos _ _ (by simpa [Subarray.size] using h), getElem?_pos cells _ h]
      change some (cells[0+i.toNat]'(by omega)) = some cells[i.toNat]
      simp
    · rw [getElem?_neg _ _ (by simpa [Subarray.size] using h), getElem?_neg cells _ h]
  simp [runOp, liveAt, readArg, full, atIndex, bind, Except.bind, pure, Except.pure]

end Vive.Std.HeapStorage
