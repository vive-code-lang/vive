-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Writes
import Vive.Core.Check.Flow.Products
import Vive.Core.Check.Flow.Unpack
import Vive.Core.Check.Flow.Calls

namespace Vive.Core.Check.Flow
open Edits

private theorem edits (pairs : Paired c op) : Result.Ensures (Both c op s) (transfer c pc held s op) := by
  by_cases distinct : repeated op = false
  · exact simple distinct
  unfold repeated at distinct
  split at distinct <;> first
    | exact cleanup
    | exact endLoans
    | exact inject
    | exact caseOf
    | exact pack
    | exact unpack pairs
    | exact call
    | contradiction

/-- Both outcomes of the actual transfer preserve all untouched
    slots. Every fresh partition belongs to a nominal place. The
    shape premise concerns only paired unpack operations. -/
theorem transfer_edits (pairs : Paired c op) (run : transfer c pc held s op = .ok (a,b)) :
    Edited c op s a ∧ Edited c op s b := by
  have spec := edits (pc := pc) (held := held) (s := s) pairs
  unfold Result.Ensures at spec
  exact spec _ run

def Placed (c : TransferScope) (s : Live) := ∀ i, ordinary s[i]! ∨ Partitionable c i

theorem Edited.placed (ok : Placed c s) (step : Edited c op s t) : Placed c t := by
  intro i
  rcases step.cell i with same | fresh
  · rw [same]; exact ok i
  exact fresh.2

end Vive.Core.Check.Flow

