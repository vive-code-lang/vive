-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Access

/-! Operand access, transfer and a possible window preflight report distinct causes. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow

private def transferAt (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :=
  let held := if c.loanStates then loans.roots.contains else fun _ => false
  Check.transfer c.scope pc held s op

def preflight (c : Config) (s onYes onNo : Live) (op : Op) : CheckedStep (Live × Live) := do
  match op with
  | .call _ _ _ (_ :: _) =>
    let joined ← (joinLive c.slots s onNo).mapError Cause.preflight
    return (onYes,joined.getD s)
  | _ => return (onYes,onNo)

def outcomes (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : CheckedStep (Live × Live) := do
  FlowIssues.access c pc s loans op
  let (onYes,onNo) ← (transferAt c pc s loans op).mapError Cause.transfer
  preflight c s onYes onNo op

private theorem projected (r : Result α) : publish d pc (r.mapError Cause.transfer) = d.atInstruction pc r := by
  cases r <;> rfl

private theorem joined (r : Result α) : publish d pc (r.mapError Cause.preflight) =
    d.atInstruction pc (r.mapError fun e => "window preflight and call refusal: " ++ e) := by
  cases r <;> rfl

private theorem preflight_eq (c : Config) (s y n : Live) (op : Op) :
    publish c.scope.decl pc (preflight c s y n op) =
    match op with
    | .call _ _ _ (_ :: _) => do
      let next ← c.scope.decl.atInstruction pc ((joinLive c.slots s n).mapError (fun e => "window preflight and call refusal: " ++ e))
      return (y,next.getD s)
    | _ => pure (y,n) := by
  unfold preflight
  split <;> simp only [publish_bind,joined,publish_ok,pure,Except.pure]

theorem outcomes_eq (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) :
    Check.Flow.outcomes c pc s loans op = publish c.scope.decl pc (FlowIssues.outcomes c pc s loans op) := by
  simp only [Check.Flow.outcomes,FlowIssues.outcomes,publish_bind,←access_eq,projected,transferAt,preflight_eq]
  rfl

end ViveProofs.Diagnostics.FlowIssues
