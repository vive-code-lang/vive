-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Progress
import Vive.Native

namespace FifoProgress
open Vive

def Verdict.describe (n : Nat) : Verdict → String
  | .bounded => s!"bounded within {n} turns"
  | .wait w => s!"wait at proc {w.proc} pc {w.pc}, prefix {w.choices}"
  | .inconclusive => "inconclusive"

/-- Require bounded return before rendering C for this same checked executable. -/
def emitBounded (p : LowLevel.Checked) (e : LowLevel.Executable p) (n : Nat) : Frontend.Result String :=
  match check p e n with
  | .bounded => Native.emit p e
  | other => .error (other.describe n)

theorem emitBounded_ok {p : LowLevel.Checked} {e : LowLevel.Executable p} {n : Nat} {code : String} :
    emitBounded p e n = .ok code ↔ check p e n = .bounded ∧ Native.emit p e = .ok code := by
  cases h : check p e n <;> simp [emitBounded,h]

/-- Successful output inherits the source machine's turn bound. The C text is
    exactly the existing native emitter's output by `emitBounded_ok`. -/
theorem emitted_returns {p : LowLevel.Checked} {e : LowLevel.Executable p} {n : Nat} {code : String}
    (emitted : emitBounded p e n = .ok code) (id : Nat) (ts : List (Language.Turn Standard.Event))
    (enough : n ≤ ts.length) :
    ∃ ok x h, Language.run (Standard.runtime 1 Standard.ticket) p.image
      (.active e.mainId 0 (e.initial id)) e.shared ts = some (.returned ok x,h) :=
  checked_bound (emitBounded_ok.mp emitted).1 id ts enough

end FifoProgress

#print axioms FifoProgress.emitBounded_ok
#print axioms FifoProgress.emitted_returns

