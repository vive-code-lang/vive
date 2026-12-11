-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Live
import Vive.Core.Requirements.Structural

/-! Join two arrival states at a control-flow site. Equal slots preserve
    their identity; different read loans retain their possible parents. -/
namespace Vive.Core.Check

private def ownershipConflict (slot : Slot) (old incoming : SlotState) : String :=
  let reason := s!"different ownership states for '{slot.name}' at join"
  match old.present, incoming.present with
  | some true, some false | some false, some true =>
    reason ++ ". The slot is live on one path and vacant on another. Make the states agree or handle the paths separately"
  | _, _ => reason

@[inline] def joinDifferent (slots : Array Slot) (i : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  let slot := slots[i]!
  if slot.ty.isLoan then
    if let some joined := old.joinReads? incoming slots.size then return joined
  unless inline slot.canForget do throw (ownershipConflict slot old incoming)
  return .maybeScalar

-- Borrow the declaration and its type once per differing slot.
@[noinline] private def scalar (slot : @& Slot) := inline slot.ty.isScalar

/-- Once a scalar has lost certainty at a join, further arrivals cannot
    restore it. Equal states, including shared loans, also need no merge. -/
@[macro_inline] def absorbsArrival (slot : Slot) (a b : SlotState) :=
  withPtrEq a b (fun _ => ((a matches .maybeScalar) && scalar slot) ||
    decide (a = b)) (by intro eq; simp [eq])

/-- A definite scalar losing agreement becomes uncertain. -/
@[macro_inline] def definiteScalar (slot : Slot) (value : SlotState) :=
  (value matches .live | .vacant) && scalar slot

/-- Specialize the readers after checking the frame widths once.
    Both paths visit the same slot indices in ascending order. -/
@[specialize] def joinLive.scan (slots : Array Slot) (old incoming : Fin slots.size → SlotState)
    (i : Nat) (changed : Bool) (result : Live) : Result (Option Live) :=
  if has : i < slots.size then do
    let j : Fin slots.size := ⟨i, has⟩
    let previous := old j
    let next := incoming j
    if absorbsArrival slots[i] previous next then
      scan slots old incoming (i+1) changed result
    else if definiteScalar slots[i] previous then
      scan slots old incoming (i+1) true (result.set! i .maybeScalar)
    else
      let joined ← joinDifferent slots i previous next
      if previous != joined then
        scan slots old incoming (i+1) true (result.set! i joined)
      else scan slots old incoming (i+1) changed result
  else .ok (if changed then some result else none)
termination_by slots.size - i

/-- Locate the first slot that needs a merge without carrying an output frame. -/
@[specialize] def joinLive.firstPending (slots : Array Slot)
    (old incoming : Fin slots.size → SlotState) (i : Nat) : Nat :=
  if h : i < slots.size then
    if absorbsArrival slots[i] (old ⟨i,h⟩) (incoming ⟨i,h⟩) then
      firstPending slots old incoming (i + 1)
    else i
  else slots.size
termination_by slots.size - i

private theorem firstPending_self (slots : Array Slot) (read : Fin slots.size → SlotState)
    (i : Nat) : joinLive.firstPending slots read read i = slots.size := by
  by_cases h : i < slots.size
  · have same (v : SlotState) : absorbsArrival slots[i] v v :=
      Bool.or_eq_true_iff.mpr (.inr (decide_eq_true rfl))
    rw [joinLive.firstPending, dif_pos h, if_pos (same _), firstPending_self]
  · rw [joinLive.firstPending, dif_neg h]
termination_by slots.size - i

/-- `none` means that the arrival leaves the old join unchanged. Shared
    frames skip the search. Otherwise resume at the first pending slot. -/
def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) :=
  if h : slots.size ≤ old.size ∧ slots.size ≤ incoming.size then
    let a := fun i : Fin slots.size => old[i.val]'(by omega)
    let b := fun i : Fin slots.size => incoming[i.val]'(by omega)
    let first := Thunk.mk fun _ => joinLive.firstPending slots a b 0
    if withPtrEq old incoming (fun _ => first.get == slots.size) (by
      intro eq
      subst incoming
      exact beq_iff_eq.mpr (firstPending_self slots a 0)) then .ok none
    else joinLive.scan slots a b first.get false old
  else
    joinLive.scan slots (fun i => old[i.val]!) (fun i => incoming[i.val]!)
      0 false old

end Vive.Core.Check
