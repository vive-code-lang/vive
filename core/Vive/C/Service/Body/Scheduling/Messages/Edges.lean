-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Response
import Vive.C.Service.Body.Scheduling.Edges
import Vive.C.Service.Body.Scheduling.Resolution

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

/-- A turn outside the FIFO protocol retains the same queue in both
    builds. Compare the stored fields without reconstructing the journal. -/
instance : Decidable (Agrees s p io t) :=
  match found : (statement (s.1.locate p)).bind atSite with
  | none => decidable_of_iff _ ((preserves found).trans view_eq).symm
  | some _ => by unfold Agrees; infer_instance

def monitor (defs : Definitions) : Goal :=
  ⟨fun _ => true,Edges.all .channel (fun s p io t => decide (Agrees s p io t)) defs⟩

theorem edge (mode : Bool) (ok : (monitor defs).always s) (ran : (step defs i b s).run cfg = some t) :
    Entry mode s (s.1.route i) cfg.channelIO t := by
  have both : Agrees s (s.1.route i) cfg.channelIO t := of_decide_eq_true (Edges.sound ok ran)
  cases mode <;> first | exact both.1 | exact both.2

end Vive.C.Service.Body.Scheduling.Messages
