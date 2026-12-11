-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.Provider.Scheduled

/-! Each possible reference outcome follows a successor admitted by the
    call-frame analysis, including a scheduler's denial or protocol reply. -/
namespace Vive.Core.CallFrame
open Reference

theorem ordinary (ran : runOp policy s m op = .ok out) : out.ok = true ∨ CallFrame.canRefuse op :=
  (runOp_outcome ran).imp_right allowed

theorem denied (h : MayDeny op) : CallFrame.canRefuse op := by cases h <;> rfl

theorem scheduled (event : Provider.Observed d op s ok t) : ok = true ∨ CallFrame.canRefuse op := by
  cases event <;> first | exact .inl rfl | exact .inr rfl

end Vive.Core.CallFrame
