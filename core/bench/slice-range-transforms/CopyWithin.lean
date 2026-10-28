import Vive.Values.Reference.Operations

namespace Vive.Std.WordCopy
open Vive.Values Vive.Values.Reference

private theorem step (live : Array Value) (first stop dest : UInt64) :
    let slots : Slots := #[some (.buffer cap live)]
    runOp policy slots mem (.copyWordsWithin 0 (.lit first) (.lit stop) (.lit dest)) =
      (do
        let some after := IndexedBuffer.copyWithin live first.toNat stop.toNat dest.toNat | return ⟨false, slots, mem⟩
        return ⟨true, slots.set! 0 (some (.buffer cap after)), mem⟩) := by
  rfl

theorem accepted (live : Array Value) (first stop dest : UInt64)
    (valid : first.toNat ≤ stop.toNat ∧ stop.toNat ≤ live.size ∧ dest.toNat ≤ live.size ∧
      stop.toNat-first.toNat ≤ live.size-dest.toNat) :
    runOp policy #[some (.buffer cap live)] mem (.copyWordsWithin 0 (.lit first) (.lit stop) (.lit dest)) =
      .ok ⟨true, #[some (.buffer cap (live.extract 0 dest.toNat ++ live.extract first.toNat stop.toNat ++
          live.extract (dest.toNat+(stop.toNat-first.toNat)) live.size))], mem⟩ := by
  rw [step]
  simp only [IndexedBuffer.copyWithin, if_pos valid]
  first | rfl | done

theorem refused (live : Array Value) (first stop dest : UInt64)
    (invalid : ¬(first.toNat ≤ stop.toNat ∧ stop.toNat ≤ live.size ∧ dest.toNat ≤ live.size ∧
      stop.toNat-first.toNat ≤ live.size-dest.toNat)) :
    runOp policy #[some (.buffer cap live)] mem (.copyWordsWithin 0 (.lit first) (.lit stop) (.lit dest)) =
      .ok ⟨false, #[some (.buffer cap live)], mem⟩ := by
  rw [step]
  simp only [IndexedBuffer.copyWithin, if_neg invalid]

#print axioms accepted
#print axioms refused
end Vive.Std.WordCopy
