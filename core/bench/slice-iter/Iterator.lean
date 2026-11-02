import Vive.Core.Span
import Vive.Core.Reference.Operations

namespace Vive.Std.SliceIter
open Vive.Core Vive.Core.Reference

theorem indices (first stop skip : Nat) (fits : skip < stop - first) :
    first ≤ first + skip ∧ first + skip < stop ∧
    first ≤ stop - skip - 1 ∧ stop - skip - 1 < stop := by omega

/-- Skipping past either end consumes the whole unread interval. -/
theorem exhaustive (first stop skip : Nat) (ordered : first ≤ stop)
    (past : ¬ skip < stop - first) : stop ≤ first + skip ∧ stop - stop = 0 := by omega

/-- Checked slice.get returns precisely the element at this descriptor's
    offset, without moving it or changing allocator memory. -/
theorem actual_borrow (data : Subarray Value) (idx : UInt64) (v : Value)
    (inside : data[idx.toNat]? = some v) :
    runOp policy #[some (.slice data.array data.start data.stop),none] mem
      (.borrowCell 1 0 (.lit idx)) =
      .ok ⟨true, #[some (.slice data.array data.start data.stop), some (.reference v)],mem⟩ := by
  simp [runOp, liveAt, readArg, Span.restore_endpoints, inside, bind, Except.bind, pure, Except.pure]

theorem actual_exhausted (data : Subarray Value) (idx : UInt64) (outside : data[idx.toNat]? = none) :
    runOp policy #[some (.slice data.array data.start data.stop),none] mem
      (.borrowCell 1 0 (.lit idx)) =
      .ok ⟨false, #[some (.slice data.array data.start data.stop),none],mem⟩ := by
  simp [runOp, liveAt, readArg, Span.restore_endpoints, outside, bind, Except.bind, pure, Except.pure]

end Vive.Std.SliceIter
