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
def emitGroup (c : FifoProgress.Client) (n : Nat) : Frontend.Result String :=
  match check c.model c.entry n with
  | .admitted => c.code
  | other => .error (other.describe n)

theorem emitGroup_ok {c : FifoProgress.Client} {n : Nat} {code : String} :
    emitGroup c n = .ok code ↔ check c.model c.entry n = .admitted ∧ c.code = .ok code := by
  cases h : check c.model c.entry n <;> simp [emitGroup,h]

end FifoGroup

#print axioms FifoGroup.emitGroup_ok

