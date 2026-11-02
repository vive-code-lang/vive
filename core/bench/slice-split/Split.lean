import Vive.Core.Span
import Vive.Core.Reference.Operations

namespace Vive.Std.SlicePredicateSplit
open Vive.Core Vive.Core.Reference

/-- At a separator the returned slice and the remaining slice partition the
    old range except for exactly that separator, including either empty edge. -/
theorem separated (order : lo ≤ i) (inside : i < hi) (back : Bool) :
    let part := if back then (i+1, hi) else (lo, i)
    let rest := if back then (lo, i) else (i+1, hi)
    lo ≤ part.1 ∧ part.1 ≤ part.2 ∧ part.2 ≤ hi ∧
    lo ≤ rest.1 ∧ rest.1 ≤ rest.2 ∧ rest.2 ≤ hi ∧
    (part.2 - part.1) + 1 + (rest.2 - rest.1) = hi-lo ∧
    rest.2-rest.1 < hi-lo := by
  cases back <;> simp <;> omega

/-- After a false predicate, the candidate set shrinks by one even for a
    stateful predicate. The previously tested index cannot be tested again. -/
theorem advance (start : lo ≤ pos) (stop : pos ≤ hi) (back : Bool)
    (pending : pos ≠ (if back then lo else hi)) :
    let index := if back then pos-1 else pos
    let next := if back then index else index+1
    lo ≤ index ∧ index < hi ∧ lo ≤ next ∧ next ≤ hi ∧
    (if back then next-lo else hi-next) + 1 = (if back then pos-lo else hi-pos) := by
  cases back <;> simp_all <;> omega

/-- Skipping the last predicate in a bounded split returns the full remaining
    span on the original backing and preserves all allocator memory. -/
theorem returned_part (source part : Subarray Value) (start size : UInt64)
    (projected : Span.project source start.toNat size.toNat = some part) :
    runOp policy #[some (.slice source.array source.start source.stop), none] mem
      (.openSlice 1 0 (.lit start) (.lit size)) =
      .ok ⟨true, #[some (.slice source.array source.start source.stop),
        some (.slice part.array part.start part.stop)], mem⟩ ∧
    ∀ i, part[i]? = if i < size.toNat then source[start.toNat+i]? else none := by
  constructor
  · simp [runOp, liveAt, readArg, Span.restore_endpoints, projected, bind, Except.bind, pure, Except.pure]
  · exact Span.read_project projected

#print axioms separated
#print axioms advance
#print axioms returned_part
end Vive.Std.SlicePredicateSplit
