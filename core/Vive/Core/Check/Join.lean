-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects

/-! Join two arrival states at a control-flow site. Equal slots preserve
    their identity; different read loans retain their possible parents. -/
namespace Vive.Core.Check

def joinDifferent (slots : Array Slot) (i : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  let slot := slots[i]!
  if slot.ty.isLoan then
    if let some joined := old.joinReads? incoming slots.size then return joined
  unless slot.canForget do throw s!"different ownership states for '{slot.name}' at join"
  return .maybeScalar

/-- `none` means that the incoming state leaves the previous join unchanged. -/
def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) := do
  let mut result := old
  let mut changed := false
  for i in [:slots.size] do
    let previous := old[i]!
    let next := incoming[i]!
    if previous != next then
      let joined ← joinDifferent slots i previous next
      if previous != joined then
        result := result.set! i joined
        changed := true
  return if changed then some result else none

end Vive.Core.Check
