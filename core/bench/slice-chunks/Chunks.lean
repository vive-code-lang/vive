import Vive.Core.Span
import Vive.Core.Reference.Operations

namespace Vive.Std.SliceChunks
open Vive.Core Vive.Core.Reference

/-- The checked instruction used by both constructors returns the word quotient
    and remainder together. A zero width leaves both result slots vacant. -/
theorem division (length width : UInt64) :
    runOp policy #[none, none] mem (.divmod 0 1 (.lit length) (.lit width)) =
    if width == 0 then .ok ⟨false, #[none, none], mem⟩
    else .ok ⟨true, #[some (.word (length/width)), some (.word (length%width))], mem⟩ := by
  by_cases zero : width == 0 <;>
    simp [runOp, readArg, zero, bind, Except.bind, pure, Except.pure]

/-- The partial chunk adjoins the complete chunks. The inexact count fits a
    word even when the input length is the largest representable word. -/
theorem geometry (n width : Nat) (pos : 0 < width) :
    n % width < width ∧ width * (n / width) + n % width = n ∧
    n / width + (if n % width = 0 then 0 else 1) ≤ n := by
  have parts := Nat.mod_add_div n width
  have fit : n / width ≤ width * (n / width) := by
    simpa using Nat.mul_le_mul_right (n/width) pos
  refine ⟨Nat.mod_lt n pos, by omega, ?_⟩
  split <;> omega

/-- With an outstanding partial end, taking a full chunk preserves the
    partial, while taking the partial leaves just complete chunks. -/
theorem remove_full (k width short : Nat) :
    (k+1)*width+short = width+(k*width+short) := by
  rw [Nat.succ_mul]
  omega

theorem remove_short (k width short : Nat) :
    (k*width+short)-short = k*width := by omega

/-- Front and back pops are subranges of the same unread interval. Both remove
    exactly the selected number of residents. -/
theorem pop_span {front stop size : Nat} (within : front ≤ stop) (fits : size ≤ stop-front)
    (right : Bool) :
    let i := if right then stop-size else front
    front ≤ i ∧ i+size ≤ stop ∧
      (if right then i-front else stop-(front+size)) + size = stop-front := by
  cases right <;> simp <;> omega

/-- The open operation preserves the original backing and returns the same
    residents. This also covers an empty exact remainder. -/
theorem open_chunk (source part : Subarray Value) (start size : UInt64)
    (projected : Span.project source start.toNat size.toNat = some part) :
    runOp policy #[some (.slice source.array source.start source.stop), none] mem
      (.openSlice 1 0 (.lit start) (.lit size)) =
      .ok ⟨true, #[some (.slice source.array source.start source.stop),
        some (.slice part.array part.start part.stop)], mem⟩ ∧
    ∀ i, part[i]? = if i < size.toNat then source[start.toNat+i]? else none := by
  constructor
  · simp [runOp, liveAt, readArg, Span.restore_endpoints, projected, bind, Except.bind, pure, Except.pure]
  · exact Span.read_project projected

end Vive.Std.SliceChunks
