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

/-- Once a scalar has lost certainty at a join, further arrivals cannot
    restore it. Equal states, including shared loans, also need no merge. -/
@[inline] def absorbsArrival (slots : Array Slot) (i : Nat) (a b : SlotState) :=
  withPtrEq a b (fun _ => ((a matches .maybeScalar) && inline slots[i]!.ty.isScalar) ||
    decide (a = b)) (by intro eq; simp [eq])

/-- Specialize the readers after checking the frame widths once.
    Both paths visit the same slot indices in ascending order. -/
@[specialize] def joinLive.scan (slots : Array Slot) (old incoming : Fin slots.size → SlotState)
    (i : Nat) (changed : Bool) (result : Live) :
    (count : Nat) → i + count ≤ slots.size → Result (Option Live)
  | 0, _ => .ok (if changed then some result else none)
  | remaining + 1, h => do
    have rest : i + 1 + remaining ≤ slots.size := by omega
    let j : Fin slots.size := ⟨i, by omega⟩
    let previous := old j
    let next := incoming j
    if !absorbsArrival slots i previous next then
      let joined ← joinDifferent slots i previous next
      if previous != joined then
        scan slots old incoming (i+1) true (result.set! i joined) remaining rest
      else scan slots old incoming (i+1) changed result remaining rest
    else scan slots old incoming (i+1) changed result remaining rest

/-- `none` means that the incoming state leaves the previous join unchanged. -/
def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) :=
  if h : slots.size ≤ old.size ∧ slots.size ≤ incoming.size then
    joinLive.scan slots (fun i => old[i.val]'(by omega)) (fun i => incoming[i.val]'(by omega))
      0 false old slots.size (by omega)
  else
    joinLive.scan slots (fun i => old[i.val]!) (fun i => incoming[i.val]!)
      0 false old slots.size (by omega)

end Vive.Core.Check
