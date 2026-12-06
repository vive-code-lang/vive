-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects

/-! Join two arrival states at a control-flow site. Equal slots preserve
    their identity; different read loans retain their possible parents. -/
namespace Vive.Core.Check

@[inline] def joinDifferent (slots : Array Slot) (i : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  let slot := slots[i]!
  if slot.ty.isLoan then
    if let some joined := old.joinReads? incoming slots.size then return joined
  unless inline slot.canForget do throw s!"different ownership states for '{slot.name}' at join"
  return .maybeScalar

/-- `none` means that the incoming state leaves the previous join unchanged. -/
def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) :=
  scan 0 false old slots.size
where
  -- Equal slots need neither a new state nor a monadic loop result.
  scan (i : Nat) (changed : Bool) (result : Live) : Nat → Result (Option Live)
    | 0 => .ok (if changed then some result else none)
    | remaining + 1 => do
      let previous := old[i]!
      let next := incoming[i]!
      if previous != next then
        let joined ← joinDifferent slots i previous next
        if previous != joined then
          scan (i+1) true (result.set! i joined) remaining
        else scan (i+1) changed result remaining
      else scan (i+1) changed result remaining

end Vive.Core.Check
