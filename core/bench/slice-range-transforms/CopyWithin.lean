import Vive.Values.Reference.Operations

namespace Vive.Std.WordCopy
open Vive.Values Vive.Values.Reference

theorem accepted (live : Array Value) (first stop dest : UInt64)
    (valid : first.toNat ≤ stop.toNat ∧ stop.toNat ≤ live.size ∧ dest.toNat ≤ live.size ∧
      stop.toNat-first.toNat ≤ live.size-dest.toNat) :
    runOp policy #[some (.buffer cap live)] mem (.copyWordsWithin 0 (.lit first) (.lit stop) (.lit dest)) =
      .ok ⟨true, #[some (.buffer cap (live.extract 0 dest.toNat ++ live.extract first.toNat stop.toNat ++
          live.extract (dest.toNat+(stop.toNat-first.toNat)) live.size))], mem⟩ := by
  simp [runOp, readBuffer, liveAt, readArg, IndexedBuffer.copyWithin, valid, bind, Except.bind, pure, Except.pure]

theorem refused (live : Array Value) (first stop dest : UInt64)
    (invalid : ¬(first.toNat ≤ stop.toNat ∧ stop.toNat ≤ live.size ∧ dest.toNat ≤ live.size ∧
      stop.toNat-first.toNat ≤ live.size-dest.toNat)) :
    runOp policy #[some (.buffer cap live)] mem (.copyWordsWithin 0 (.lit first) (.lit stop) (.lit dest)) =
      .ok ⟨false, #[some (.buffer cap live)], mem⟩ := by
  simp [runOp, readBuffer, liveAt, readArg, IndexedBuffer.copyWithin, invalid, bind, Except.bind, pure, Except.pure]

#print axioms accepted
#print axioms refused
end Vive.Std.WordCopy
