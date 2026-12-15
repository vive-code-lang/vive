-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Outcomes

/-! The exact operation or exit obligation responsible for failure at a promoted state. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow

def request (c : Config) (pc no : Nat) :=
  c.scope.decl.body[pc]!.words.getLast? == some refusalLabel && (c.code[no]? matches some (.ret false))

def forwarded (c : Config) (pc : Nat) (op : Op) (no : Nat) := c.possible pc op && request c pc no

/-- Classification at the promoted state. Only the operation's
    propagated refusal checks a return at the sending instruction. -/
def emission (c : Config) (pc : Nat) (input : Payload) : CheckedStep Unit := do
  match c.code[pc]! with
  | .ret ok => (checkReturn c.scope.decl input.live ok c.scope.program.records).mapError (Cause.result ok)
  | .step op _ no =>
    let (_,onNo) ← FlowIssues.outcomes c pc input.live input.loans op
    if forwarded c pc op no then (checkReturn c.scope.decl onNo false c.scope.program.records).mapError Cause.propagated else .ok ()
  | _ => .ok ()

private theorem done {d : Proc} (ok : Bool) (run : Result Unit) (value : α) :
    status (d.atInstruction pc run >>= fun _ => pure value) = publish d pc (run.mapError (Cause.result ok)) := by
  cases run <;> rfl

private theorem returns {d : Proc} (run : Result Unit) (value : α) :
    status (d.atInstruction pc (run.mapError fun e => s!"{e} when '?' returns err from procedure '{d.sourceName}'") >>=
      fun _ => pure value) = publish d pc (run.mapError Cause.propagated) := by cases run <;> rfl

theorem emission_eq (c : Config) (pc : Nat) (input : Payload) (rest : List Edge) :
    status (emit c pc input rest) = publish c.scope.decl pc (emission c pc input) := by
  unfold emit emission
  rw [c.returnPlan_eq]
  cases c.code[pc]! with
  | fault | jump _ => rfl
  | ret ok => exact done ok _ _
  | step op y n =>
    simp only [accepted_eq,outcomes_eq,forwarded]
    cases FlowIssues.outcomes c pc input.live input.loans op with
    | error e => cases c.possible pc op <;> rfl
    | ok ys =>
      simp only [publish_ok,bind,Except.bind]
      by_cases enabled : c.possible pc op
      · simp only [enabled,Bool.true_and,if_true]
        change status (if request c pc n then _ else _) = _
        by_cases sends : request c pc n
        · simp only [if_pos sends]
          exact returns _ _
        · simp only [if_neg sends]
          rfl
      · simp only [Bool.eq_false_iff.mpr enabled,Bool.false_and,Bool.false_eq_true,if_false]
        rfl

theorem emission_iff : emit c pc input rest = .error msg ↔
    ∃ why, emission c pc input = .error why ∧ msg = display c.scope.decl pc why := by
  rw [←status_iff,emission_eq,failure_iff]

end ViveProofs.Diagnostics.FlowIssues
