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

def agrees (s : State) (p : Path) (io : Bool) (t : State) :=
  decide (Entry true s p io t ∧ Entry false s p io t)

def monitor (defs : Definitions) : Goal :=
  ⟨fun _ => true,Edges.all .channel agrees defs⟩

theorem edge (mode : Bool) (ok : (monitor defs).always s) (ran : (step defs i b s).run cfg = some t) :
    Entry mode s (s.1.route i) cfg.channelIO t := by
  have both : Entry true s (s.1.route i) cfg.channelIO t ∧ Entry false s (s.1.route i) cfg.channelIO t :=
    of_decide_eq_true (Edges.sound ok ran)
  cases mode <;> first | exact both.1 | exact both.2

end Vive.C.Service.Body.Scheduling.Messages
