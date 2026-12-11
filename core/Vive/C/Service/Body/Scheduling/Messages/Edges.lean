-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Response
import Vive.C.Service.Body.Scheduling.Edges

/-!
# Checking both FIFO profiles at each effect boundary

Each selected queue operation agrees with the physical queue
and the continuation in both observation modes. Non-FIFO steps
preserve the queue. The check covers every next-turn decision.
-/
namespace Vive.C.Service.Body.Scheduling.Messages

open Vive.Runtime.Service (RunOptions)

def Agrees (s : State) (p : Path) (io : Bool) (t : State) :=
  Entry true s p io t ∧ Entry false s p io t

private theorem preserves (absent : ((statement (s.1.locate p)).bind atSite) = none) :
    Agrees s p io t ↔ view t.2 = view s.2 := by
  have no (mode) : issue mode s p io = none := by simp [issue,absent]
  simp [Agrees,Entry,responds,markAt,target,no,project,absent]
  exact congrArg erase

local instance : DecidableEq FIFO := fun a b => withPtrEqDecEq a b fun _ => inferInstance

private instance : Decidable (view w = view z) := decidable_of_iff _ view_eq.symm
private instance : Decidable (Agrees s p io t) := by unfold Agrees; infer_instance

/-- Outside a FIFO operation, compare the physical fields once.
    Both observation modes and both I/O answers share this test. -/
private def check (s : State) (p : Path) (_ : Bool) : Edges.Check :=
  match (statement (s.1.locate p)).bind atSite with
  | none => .fixed fun t => decide (view t.2 = view s.2)
  | some _ => .channel fun io t => decide (Agrees s p io t)

def checks : Monitor := {turn := Edges.onPath check}

def monitor (defs : Definitions) : Goal := checks.goal defs

theorem edge (mode : Bool) (ok : (monitor defs).always s) (ran : (step defs i b s).run cfg = some t) :
    Entry mode s (s.1.route i) cfg.channelIO t := by
  have hit := Edges.sound ok ran
  have both : Agrees s (s.1.route i) cfg.channelIO t := by
    unfold check at hit
    split at hit
    · rename_i absent
      exact (preserves absent).mpr (of_decide_eq_true hit)
    · exact of_decide_eq_true hit
  cases mode <;> first | exact both.1 | exact both.2

end Vive.C.Service.Body.Scheduling.Messages
