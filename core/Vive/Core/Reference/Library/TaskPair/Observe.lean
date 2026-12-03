-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Atomic

/-! Record every returned provider call inside a cooperative
    pair. Atomic operations carry their posted event and
    other replies remain visible as separate marks. -/
namespace Vive.Core.Reference.Library.TaskPair

open Interleaving.CallTree (Observe Quiet)
open TaskGroup.Scheduled (Mark TokenObserver note)

def tokenMark : List Mark → Mark | [.atomic e] => .atomic e | _ => .other

def observe : Observe Mark := {TaskGroup.Scheduled.observe with
  answer := fun decl args m out => [tokenMark (TaskGroup.Scheduled.observe.answer decl args m out)]}

theorem quiet : Quiet observe := TaskGroup.Scheduled.quiet

instance : TokenObserver observe where
  silent := quiet
  reads := by
    intro decl args m out sym event where_ valid
    change [tokenMark (TaskGroup.Scheduled.observe.answer decl args m out)] = note event
    rw [TokenObserver.reads (o := TaskGroup.Scheduled.observe) where_ valid]
    cases event <;> rfl

end Vive.Core.Reference.Library.TaskPair
