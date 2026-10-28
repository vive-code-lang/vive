import Vive.Values.Reference.Operations

namespace Vive.Std.MapFilter
open Vive.Values Vive.Values.Reference

/-- Visiting the current bucket transfers the original hash, key and value together.
    The other register holds the sparse backing with exactly that vacancy. -/
theorem visit_original (cells : Array (Option Value)) (pos hash : UInt64)
    (present : cells[pos.toNat]? = some (some (.record [.word hash, key, value]))) :
    runOp policy #[some (.indexed live cells), none] mem (.stake 0 (.lit pos) 1) =
      .ok ⟨true, #[some (.indexed (live-1) (cells.set! pos.toNat none)),
        some (.record [.word hash, key, value])], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, present, bind, Except.bind, pure, Except.pure]

/-- Refilling consumes the value supplied by the caller and returns the original key
    and cached hash to the same slot, leaving allocation memory unchanged. -/
theorem refill_value (cells : Array (Option Value)) (pos hash : UInt64)
    (vacant : cells[pos.toNat]? = some none) :
    let bucket := Value.record [.word hash, key, replacement]
    runOp policy #[some (.indexed live cells), some bucket] mem (.sput 0 (.lit pos) 1) =
      .ok ⟨true, #[some (.indexed (live+1) (cells.set! pos.toNat (some bucket))), none], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, vacant, bind, Except.bind, pure, Except.pure]

/-- Backshifting into a real hole moves the complete original bucket, vacates the
    source, and neither changes the live count nor invokes the allocator. -/
theorem shift_bucket (cells : Array (Option Value)) (hole source : UInt64)
    (vacant : cells[hole.toNat]? = some none)
    (present : cells[source.toNat]? = some (some original)) :
    runOp policy #[some (.indexed live cells)] mem (.smove 0 (.lit source) 0 (.lit hole)) =
      .ok ⟨true, #[some (.indexed live ((cells.set! source.toNat none).set! hole.toNat (some original)))], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, vacant, present, bind, Except.bind, pure, Except.pure]

/-- Number occupied positions in scan order, starting just after the chosen vacancy. -/
def rotated (cap gap pos : Nat) := if gap < pos then pos-gap-1 else cap-gap-1+pos

theorem boundary_last (valid : gap < cap) : rotated cap gap gap = cap-1 := by
  simp [rotated]
  omega

/-- Before the original vacancy, advancing one physical bucket increases the rotated
    index by one even when the physical index crosses the end of the table. -/
theorem advance_before_boundary (validGap : gap < cap) (validPos : pos < cap)
    (apart : pos ≠ gap) :
    rotated cap gap (if pos+1=cap then 0 else pos+1) = rotated cap gap pos+1 := by
  by_cases wrap : pos+1=cap
  · have later : gap < pos := by omega
    simp [rotated, wrap, later]
    omega
  · by_cases later : gap < pos
    · have later' : gap < pos+1 := by omega
      simp [rotated, wrap, later, later']
      omega
    · have earlier : ¬gap < pos+1 := by omega
      simp [rotated, wrap, later, earlier]
      omega

#print axioms visit_original
#print axioms refill_value
#print axioms shift_bucket
#print axioms boundary_last
#print axioms advance_before_boundary
end Vive.Std.MapFilter
