-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Group
import Emit

namespace FifoGroup
open Vive

def Verdict.describe (n : Nat) : Verdict → String
  | .admitted => s!"deadlock-free, return bound {n} state changes"
  | .stranded trace =>
      let choices := trace.map fun t => (t.path,t.branch,t.env.1)
      s!"stranded after {trace.length} turns {choices}"
  | .inconclusive => "inconclusive"

/-- Only the no-stranded-prefix and change-bound judgment authorizes this emitter. -/
def emitGroup (p : LowLevel.Checked) (e : LowLevel.Executable p) (n : Nat) : Frontend.Result String :=
  match check p e n with
  | .admitted => Native.emit p e
  | other => .error (other.describe n)

theorem emitGroup_ok {p : LowLevel.Checked} {e : LowLevel.Executable p} {n : Nat} {code : String} :
    emitGroup p e n = .ok code ↔ check p e n = .admitted ∧ Native.emit p e = .ok code := by
  cases h : check p e n <;> simp [emitGroup,h]

end FifoGroup

#print axioms FifoGroup.emitGroup_ok

