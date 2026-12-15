-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Schedule

/-! The constructed reverse index schedules every invalidated claim.
    Draining its pending list already produces a closed plan. -/
namespace Vive.Core.CallFrame

private theorem distinct (lookup : Bodies) (needs : List Formal) :
    ((discovery lookup needs).toOption.getD []).Nodup := by
  cases h : discovery lookup needs
  · simp [Except.toOption]
  exact (Analysis.Reachable.reachableFromRoots_exact h).1

theorem inferredFrom_closed (lookup : Bodies) (needs : List Formal) :
    closed lookup (inferFrom lookup needs view) view = true := by
  simp only [inferFrom,discoveryIndex_eq]
  split
  · simp [closed]
  · exact (Scheduling.initial (lookup:=lookup) (distinct lookup needs)).closed

theorem inferredFrom_valid (p : Checked) (needs : List Formal) :
    validates p (inferFrom (bodies p) needs) = true := inferredFrom_closed _ _

theorem inferred_valid (p : Checked) : validates p (infer p) = true :=
  inferredFrom_valid p _

end Vive.Core.CallFrame
