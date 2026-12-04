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

def inferFrom (lookup : Bodies) (needs : List Formal) : Plan :=
  if needs.isEmpty then {} else
  let work := (discovery lookup needs).toOption.getD []
  let claims := work.flatMap exits
  let plan := Std.HashSet.ofList claims
  drain lookup (parents lookup work) plan claims plan

def infer (p : Checked) : Plan :=
  inferFrom (bodies p) (p.procs.flatMap fun q => demands q.code)

/-- Admission cache keys include only outcomes used at these call sites. -/
def projected (plan : Plan) (needs : List Formal) : List Claim :=
  needs.flatMap fun (name,i) => [(name,i,true),(name,i,false)].filter plan.contains

theorem inferredFrom_closed (lookup : Bodies) (needs : List Formal) :
    closed lookup (inferFrom lookup needs) = true := by
  have empty : closed lookup {} = true := by
    apply List.all_eq_true.mpr
    intro k member
    simp at member
  simp only [inferFrom]
  split
  · exact empty
  · exact (Scheduling.initial (lookup:=lookup) (distinct lookup needs)).closed

/-- The inferred set is exactly the result of running the solver
    with terminal validation on its generated index. -/
theorem inferFrom_eq (lookup : Bodies) (needs : List Formal) :
    inferFrom lookup needs =
      if needs.isEmpty then {} else
      let work := (discovery lookup needs).toOption.getD []
      let claims := work.flatMap exits
      let plan := Std.HashSet.ofList claims
      solve lookup (parents lookup work) plan claims plan := by
  simp only [inferFrom]
  split
  · rfl
  exact (settled (Scheduling.initial (lookup:=lookup) (distinct lookup needs)).closed).symm

theorem inferredFrom_valid (p : Checked) (needs : List Formal) :
    validates p (inferFrom (bodies p) needs) = true := inferredFrom_closed _ _

theorem inferred_valid (p : Checked) : validates p (infer p) = true :=
  inferredFrom_valid p _

end Vive.Core.CallFrame
