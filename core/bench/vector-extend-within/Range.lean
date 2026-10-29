import Init.Data.Array.Lemmas
import Vive.Values.Reference.Operations

namespace Vive.Std.ExtendWithin
open Vive.Values Vive.Values.Reference

/-- A source index below the original stop still selects that same original
    resident after a successful prefix of clones has been appended. -/
theorem borrow_original (base tail : Array Value) (pos : UInt64) (stop : Nat)
    (inside : pos.toNat < stop) (bound : stop ≤ base.size) (source : base[pos.toNat]? = some item) :
    runOp policy #[some (.reference (.buffer cap (base ++ tail))), none] mem
        (.borrowCell 1 0 (.lit pos)) =
      .ok ⟨true, #[some (.reference (.buffer cap (base ++ tail))), some (.reference item)], mem⟩ := by
  have inBase : pos.toNat < base.size := by omega
  have selected : (base ++ tail)[pos.toNat]? = some item := by
    rw [Array.getElem?_append]
    simp [inBase, source]
  simp [runOp, liveAt, readArg, selected, bind, Except.bind, pure, Except.pure]

/-- An empty source does not become nonempty merely because the backing grows. -/
theorem remaining (first stop appended : Nat) (valid : first ≤ stop) (done : appended ≤ stop-first) :
    stop - (first+appended) = (stop-first) - appended := by omega

#print axioms borrow_original
#print axioms remaining
end Vive.Std.ExtendWithin
