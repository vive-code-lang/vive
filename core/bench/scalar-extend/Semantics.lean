import Vive.Values.Reference.Operations

namespace Vive.Std.ScalarExtend
open Vive.Values Vive.Values.Reference

/-- The operation appends exactly the requested original values; it takes no allocator step. -/
theorem append_original (live : Array Value) (first stop : UInt64)
    (ordered : first.toNat ≤ stop.toNat) (within : stop.toNat ≤ live.size)
    (space : live.size + (stop.toNat - first.toNat) ≤ cap) :
    runOp policy #[some (.buffer cap live)] memory (.extendWithin 0 (.lit first) (.lit stop)) =
      .ok ⟨true, #[some (.buffer cap (live ++ live.extract first.toNat stop.toNat))], memory⟩ := by
  simp [runOp, liveAt, readArg, IndexedBuffer.extendWithin, ordered, within, space,
    bind, Except.bind, pure, Except.pure]
  split
  · rename_i err h
    change (Except.ok (cap,live) : Result _) = .error err at h
    contradiction
  · rename_i v h
    change (Except.ok (cap,live) : Result _) = .ok v at h
    cases h
    simp [within, space]

/-- Failure preserves the full original buffer and the allocator state. -/
theorem refuses_unchanged (live : Array Value) (first stop : UInt64)
    (invalid : ¬ (first.toNat ≤ stop.toNat ∧ stop.toNat ≤ live.size ∧
                 live.size + (stop.toNat - first.toNat) ≤ cap)) :
    runOp policy #[some (.buffer cap live)] memory (.extendWithin 0 (.lit first) (.lit stop)) =
      .ok ⟨false, #[some (.buffer cap live)], memory⟩ := by
  simp [runOp, liveAt, readArg, IndexedBuffer.extendWithin, invalid,
    bind, Except.bind, pure, Except.pure]
  split
  · rename_i err h
    change (Except.ok (cap,live) : Result _) = .error err at h
    contradiction
  · rename_i v h
    change (Except.ok (cap,live) : Result _) = .ok v at h
    cases h
    simp [invalid]

/-- For each copied slot the two byte ranges are disjoint and the destination is in bounds. -/
theorem disjoint_elements (first stop length capacity i : Nat) (within : stop ≤ length)
    (fits : length + (stop - first) ≤ capacity) (copied : i < stop - first) :
    first + i < length ∧ length ≤ length + i ∧ length + i < capacity := by omega

#print axioms append_original
#print axioms refuses_unchanged
#print axioms disjoint_elements
end Vive.Std.ScalarExtend
