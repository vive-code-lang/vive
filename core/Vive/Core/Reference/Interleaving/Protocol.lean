-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Reference.Provider.History

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Task World Activation)

/-- The protocol runtime can wait without advancing the worker, or
    complete one operation. Only a successful receive changes a slot. -/
inductive ProtocolStep (op : Op) (a : Activation) (w : World) (yes no : Nat) : Task → World → Prop
  | wait : ProtocolStep op a w yes no (.active a) w
  | advance (observed : Provider.Observed a.frame.proc.decl op a.frame.slots ok slots) :
      ProtocolStep op a w yes no
        (.active {a with frame := {a.frame with pc := if ok then yes else no,slots},held})
        {w with protocols}

theorem protocol_step {op : Vive.Std.Operation} (ran : Scheduler.runProtocol cfg a w op.model y n = .ok (next,v)) :
    ProtocolStep (.protocol op) a w y n next v := by
  unfold Scheduler.runProtocol at ran
  cases op <;> simp only [Vive.Std.ProtocolOp.model,pure_bind] at ran
  case' sendWord => obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  all_goals
    split at ran
    · contradiction
    · cases ran; exact .wait
    · first
      | cases ran; exact .advance (.protocol rfl)
      | rename_i ok _ _ _
        cases ok
        · cases ran; exact .advance .refused
        · simp only [↓reduceIte] at ran
          split at ran <;> try contradiction
          cases ran; exact .advance .received

end Vive.Core.Reference.Interleaving.Hosted
