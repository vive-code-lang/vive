import Vive.Values.Reference.Operations

namespace Vive.Std.SequenceResize
open Vive.Values Vive.Values.Reference

/-- When two destinations remain, the first successful append consumes the
    caller's clone and keeps the seed live. The final append consumes that
    same original seed and leaves every earlier value in place. -/
theorem clone_then_seed (live : Array Value) (cap : Nat) (space : live.size + 2 ≤ cap) :
    runOp policy #[some (.buffer cap live), some copy, some seed] mem (.put 0 1) =
        .ok ⟨true, #[some (.buffer cap (live.push copy)), none, some seed], mem⟩ ∧
    runOp policy #[some (.buffer cap (live.push copy)), none, some seed] mem (.put 0 2) =
        .ok ⟨true, #[some (.buffer cap ((live.push copy).push seed)), none, none], mem⟩ := by
  have first : ¬ cap ≤ live.size := by omega
  have last : ¬ cap ≤ live.size + 1 := by omega
  constructor
  · change (if cap ≤ live.size then _ else _) = _
    rw [if_neg first]
    rfl
  · have fits : ¬ cap ≤ (live.push copy).size := by simpa using last
    change (if cap ≤ (live.push copy).size then _ else _) = _
    rw [if_neg fits]
    rfl

/-- The ring writes into a vacant physical position with no relocation. Its
    live count increases once and the supplied value moves out of the caller. -/
theorem ring_seed (cells : Array (Option Value)) (pos : UInt64)
    (empty : cells[pos.toNat]? = some none) :
    runOp policy #[some (.indexed count cells), some seed] mem (.sput 0 (.lit pos) 1) =
      .ok ⟨true, #[some (.indexed (count+1) (cells.set! pos.toNat (some seed))), none], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, empty, bind, Except.bind, pure, Except.pure]

#print axioms clone_then_seed
#print axioms ring_seed
end Vive.Std.SequenceResize
