-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Edges
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.Provider.Scheduled

/-! Each possible reference outcome follows a successor admitted by the
    call-frame analysis, including a scheduler's denial or protocol reply. -/
namespace Vive.Core.CallFrame
open Reference

theorem allowed {op : Op} (h : op.canTakeFailure) : canRefuse op := by
  unfold canRefuse
  split <;> first | rfl | exact h

theorem ordinary (ran : runOp policy s m op = .ok out) : out.ok = true ∨ CallFrame.canRefuse op :=
  (runOp_outcome ran).imp_right allowed

theorem denied (h : MayDeny op) : CallFrame.canRefuse op := by cases h <;> rfl

theorem scheduled (event : Provider.Observed d op s ok t) : ok = true ∨ CallFrame.canRefuse op := by
  cases event <;> first | exact .inl rfl | exact .inr rfl

/-- The selected successor carries the validity proved for this outcome. -/
theorem sent {ins : Option Instr} {transfer : Op → Bool → α → α} {holds : α → σ → Prop}
    (here : ins = some (.step op yes no)) (possible : ok = true ∨ canRefuse op)
    (valid : holds (transfer op ok facts) t) :
    ∃ x, ((if ok then yes else no),x) ∈ outcomes ins facts (fun op ok => transfer op ok facts) ∧ holds x t :=
  ⟨_, outcome (next := fun op ok => transfer op ok facts) here possible, valid⟩

end Vive.Core.CallFrame
