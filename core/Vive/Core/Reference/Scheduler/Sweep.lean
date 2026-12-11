-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.State
import Vive.Core.ValueInputs.Cleanup

namespace Vive.Core.Reference.Scheduler

/-- Cleanup releases the same values in the same order for the scheduler's
    physical rows and the optimizer's projection of those rows. -/
structure Sweep (Banks : Type) where
  rows : Banks
  memory : Memory
  slots : Slots

@[inline] def Sweep.step (restore : α → Nat → α) (s : Sweep α) (slot : ValueInputs.BankSlot) : Sweep α :=
  let i := slot.index
  if slot.held then {s with rows := restore s.rows i}
  else if ValueInputs.bankType slot.ty then
    {s with memory := releaseSlot s.slots[i]! s.memory, slots := s.slots.set! i none}
  else s

end Vive.Core.Reference.Scheduler
