-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Writes
import Vive.Core.Check.Flow.Products
import Vive.Core.Check.Flow.Unpack
import Vive.Core.Check.Flow.Calls

namespace Vive.Core.Check
namespace Flow
open Edits

private theorem edits : Result.Ensures (Both c op s) (transfer c pc held s op) := by
  by_cases distinct : repeated op = false
  · exact simple distinct
  unfold repeated at distinct
  split at distinct <;> first
    | exact cleanup
    | exact endLoans
    | exact inject
    | exact caseOf
    | exact pack
    | exact unpack
    | exact call
    | contradiction

/-- Both outcomes preserve the width of the frame and its untouched
    slots. Every fresh partition belongs to a nominal place. -/
theorem transfer_edits (run : transfer c pc held s op = .ok (a,b)) :
    Edited c op s a ∧ Edited c op s b := by
  have spec := edits (pc := pc) (held := held) (s := s) (c := c) (op := op)
  unfold Result.Ensures at spec
  exact spec _ run

def Placed (c : TransferScope) (s : Live) := ∀ i, ordinary s[i]! ∨ Partitionable c i

theorem Edited.placed (ok : Placed c s) (step : Edited c op s t) : Placed c t := by
  intro i
  rcases step.cell i with same | fresh
  · rw [same]; exact ok i
  exact fresh.2

end Flow

theorem transfer_width (h : transfer scope pc held s op = .ok (yes,no)) :
    yes.size = s.size ∧ no.size = s.size := by
  obtain ⟨a,b⟩ := Flow.transfer_edits h
  exact ⟨a.width,b.width⟩

end Vive.Core.Check

