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
    closed lookup (inferFrom lookup needs) = true := by
  have empty : closed lookup {} = true := by
    apply List.all_eq_true.mpr
    intro k member
    simp at member
  simp only [inferFrom,discoveryIndex_eq]
  split
  · exact empty
  · exact (Scheduling.initial (lookup:=lookup) (distinct lookup needs)).closed

private def settle (lookup : Bodies) (plan : Plan) : Plan :=
  match _found : plan.toList.find? (fun k => !checks lookup plan k) with
  | none => plan
  | some k => settle lookup (plan.erase k)
termination_by plan.size
decreasing_by exact erase_smaller _ (Std.HashSet.mem_toList.mp (List.mem_of_find?_eq_some _found))

/-- With an arbitrary reverse index, remove any remaining failed claims.
    The generated index already produces a closed plan. -/
def solve (lookup : Bodies) (back : Parents) (plan : Plan) (pending : List Claim) (queued : Plan) :=
  settle lookup (drain lookup back plan pending queued)

theorem solve_closed : closed lookup (solve lookup back plan todo queued) := by
  have finish (p : Plan) : closed lookup (settle lookup p) := by
    fun_induction settle lookup p
    · rename_i h
      rw [settle,h]
      simpa [closed,List.all_eq_true,List.find?_eq_none] using h
    · rename_i h ih
      rw [settle,h]; exact ih
  exact finish _

theorem settled (ok : closed lookup (drain lookup back plan todo queued)) :
    solve lookup back plan todo queued = drain lookup back plan todo queued := by
  have h : (drain lookup back plan todo queued).toList.find? (fun k => !checks lookup (drain lookup back plan todo queued) k) = none := by
    simpa [closed,List.all_eq_true,List.find?_eq_none] using ok
  rw [solve,settle,h]

/-- The inferred set is exactly the result of running the solver
    with terminal validation on its generated index. -/
theorem inferFrom_eq (lookup : Bodies) (needs : List Formal) :
    inferFrom lookup needs =
      if needs.isEmpty then {} else
      let work := (discovery lookup needs).toOption.getD []
      let claims := work.flatMap exits
      let plan := Std.HashSet.ofList claims
      solve lookup (parents lookup work) plan claims plan := by
  simp only [inferFrom,discoveryIndex_eq]
  split
  · rfl
  exact (settled (Scheduling.initial (lookup:=lookup) (distinct lookup needs)).closed).symm

theorem inferredFrom_valid (p : Checked) (needs : List Formal) :
    validates p (inferFrom (bodies p) needs) = true := inferredFrom_closed _ _

theorem inferred_valid (p : Checked) : validates p (infer p) = true :=
  inferredFrom_valid p _

end Vive.Core.CallFrame
