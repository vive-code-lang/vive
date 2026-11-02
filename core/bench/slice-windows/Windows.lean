import Vive.Core.Span
import Vive.Core.Reference.Operations
import Vive.Core.ScopedRecords

namespace Vive.Std.SliceWindows
open Vive.Core Vive.Core.Reference

/-- A successful front or back step stays inside the original extent and
    removes exactly one start from the unread half-open interval. -/
theorem step_bounds {n width front stop : Nat} (positive : 0 < width) (fits : width ≤ n)
    (live : front < stop) (bound : stop ≤ n-width+1) (back : Bool) :
    (if back then stop-1 else front) < (if back then stop-1 else front) + width ∧
    (if back then stop-1 else front) + width ≤ n ∧
    (if back then (stop-1)-front else stop-(front+1)) + 1 = stop-front := by
  cases back <;> simp <;> omega

/-- These are the same original array residents observed by the Reference
    openSlice operation, for interior or overlapping source descriptors. -/
theorem open_window (source view : Subarray Value) (start width : UInt64)
    (valid : Span.project source start.toNat width.toNat = some view) :
    runOp policy #[some (.slice source.array source.start source.stop), none] mem
      (.openSlice 1 0 (.lit start) (.lit width)) =
      .ok ⟨true, #[some (.slice source.array source.start source.stop),
        some (.slice view.array view.start view.stop)], mem⟩ ∧
    ∀ i, view[i]? = if i < width.toNat then source[start.toNat+i]? else none := by
  constructor
  · simp [runOp, liveAt, readArg, Span.restore_endpoints, valid, bind, Except.bind, pure, Except.pure]
  · exact Span.read_project valid

/-- The checker protects a returned position's precise parent slot. This
    statement depends on the retained slot and does not inspect data pointers. -/
theorem returned_position {slots : Array SlotState} {slot source other : Nat}
    (retained : slots[slot]? = some (ScopedRecords.onExit source true))
    (readAs : ScopedRecords.checkSource (ScopedRecords.onExit source true) other = .ok ()) :
    SlotState.hasLoan slots source = true ∧ other = source := by
  refine ⟨ScopedRecords.live_protects retained, ?_⟩
  have h := ScopedRecords.checkSource_ok.mp readAs
  simp [ScopedRecords.onExit] at h
  omega

end Vive.Std.SliceWindows
