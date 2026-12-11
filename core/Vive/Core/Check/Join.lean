-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Parents
import Vive.Core.Check.Live
import Vive.Core.Requirements.Structural

/-! Join two arrival states at a control-flow site. Equal slots preserve
    their identity. Different read loans retain their possible parents. -/
namespace Vive.Core.Check

private def ownershipConflict (slot : Slot) (old incoming : SlotState) : String :=
  let reason := s!"different ownership states for '{slot.name}' at join"
  match old.present, incoming.present with
  | some true, some false | some false, some true =>
    reason ++ ". The slot is live on one path and vacant on another. Make the states agree or handle the paths separately"
  | _, _ => reason

/-- Only the declaration and the bound on parent indices govern a slot merge. -/
def joinDifferent (slot : Slot) (width : Nat) (old incoming : SlotState) : Result SlotState := do
  if let .borrowed parent _ := old then
    if incoming.origin? == some parent then return .borrowed parent
  if slot.ty.isLoan then
    if let some joined := old.joinReads? incoming width then return joined
  unless slot.canForget do throw (ownershipConflict slot old incoming)
  return .maybeScalar

-- Borrow the declaration and its type once per differing slot.
@[noinline] private def scalar (slot : @& Slot) := inline slot.ty.isScalar

/-- Once a scalar has lost certainty at a join, further arrivals cannot
    restore it. Equal states, including shared loans, also need no merge. -/
@[macro_inline] def absorbsArrival (slot : Slot) (a b : SlotState) :=
  withPtrEq a b (fun _ => match a with
    | .live => (b matches .live)
    | .vacant => (b matches .vacant)
    | .maybeScalar => scalar slot || (b matches .maybeScalar)
    | _ => decide (a = b)) (by intro eq; subst b; cases a <;> simp)

theorem absorbsArrival_iff : absorbsArrival slot a b ↔ a = .maybeScalar ∧ slot.ty.isScalar ∨ a = b := by
  unfold absorbsArrival withPtrEq
  cases a <;> simp [scalar, inline] <;> cases b <;> simp

/-- A definite scalar losing agreement becomes uncertain. -/
@[macro_inline] def definiteScalar (slot : Slot) (value : SlotState) :=
  (value matches .live | .vacant) && scalar slot

/-- A frame needs a write only if this arrival weakens the previous state. -/
@[macro_inline] def joinLive.change? (slot : Slot) (width : Nat)
    (previous next : SlotState) : Result (Option SlotState) :=
  if absorbsArrival slot previous next then .ok none
  else if definiteScalar slot previous then .ok (some .maybeScalar)
  else do
    let joined ← joinDifferent slot width previous next
    return if previous != joined then some joined else none

def joinLive.scan (slots : Array Slot) (old incoming : Live)
    (i : Nat) (changed : Bool) (result : Live) : Result (Option Live) :=
  if h : i < slots.size then do
    match ← change? slots[i] slots.size old[i]! incoming[i]! with
    | none => scan slots old incoming (i + 1) changed result
    | some v => scan slots old incoming (i + 1) true (result.set! i v)
  else .ok (if changed then some result else none)
termination_by slots.size - i

private theorem joinLive.advance {i stop : USize} (h : i < stop) : (i+1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (USize.lt_iff_toNat_lt.mp h)) stop.toNat_lt_size

/-- Read both frames and update the result with the same bounded cursor.
    The ordinary scan covers any remaining indices in the logical model. -/
private def joinLive.bounded (slots : Array Slot) (old incoming : Live)
    (fits : slots.size ≤ min old.size incoming.size) (i : USize)
    (changed : Bool) (result : Live) (wide : slots.size ≤ result.size) : Result (Option Live) :=
  if h : i < slots.usize then do
    have inside : i.toNat < slots.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)
    match ← change? (slots.uget i inside) slots.size
        (old.uget i (by omega)) (incoming.uget i (by omega)) with
    | none => bounded slots old incoming fits (i+1) changed result wide
    | some v =>
      bounded slots old incoming fits (i+1) true (result.uset i v (by omega)) (by simpa [Array.uset] using wide)
  else scan slots old incoming i.toNat changed result
termination_by slots.usize.toNat - i.toNat
decreasing_by
  all_goals
    rw [joinLive.advance h]
    exact Nat.sub_succ_lt_self _ _ (USize.lt_iff_toNat_lt.mp h)

private theorem joinLive.bounded_eq (slots : Array Slot) (old incoming : Live)
    (fits : slots.size ≤ min old.size incoming.size) (i : USize)
    (changed : Bool) (result : Live) (wide : slots.size ≤ result.size) :
    bounded slots old incoming fits i changed result wide =
      scan slots old incoming i.toNat changed result := by
  by_cases h : i < slots.usize
  · have inside : i.toNat < slots.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)
    rw [bounded, dif_pos h, scan, dif_pos inside,
      getElem!_pos old _ (by omega), getElem!_pos incoming _ (by omega)]
    dsimp only [Array.uget]
    cases change? slots[i.toNat] slots.size (old[i.toNat]'(by omega)) (incoming[i.toNat]'(by omega)) with
    | error e => rfl
    | ok next =>
      cases next <;> dsimp only [bind, Except.bind] <;> rw [bounded_eq, advance h]
      simp [Array.uset, Array.set!, Array.setIfInBounds, Nat.lt_of_lt_of_le inside wide]
  · rw [bounded, dif_neg h]
termination_by slots.usize.toNat - i.toNat
decreasing_by
  all_goals
    rw [joinLive.advance h]
    exact Nat.sub_succ_lt_self _ _ (USize.lt_iff_toNat_lt.mp h)

private theorem joinLive.scan_self (slots : Array Slot) (s : Live) (i : Nat) :
    scan slots s s i false s = .ok none := by
  by_cases h : i < slots.size
  · have same : absorbsArrival slots[i] s[i]! s[i]! :=
      absorbsArrival_iff.mpr (.inr rfl)
    rw [scan, dif_pos h]
    simp only [change?, same, ↓reduceIte, bind, Except.bind]
    exact scan_self slots s (i+1)
  · rw [scan, dif_neg h]; rfl
termination_by slots.size - i

/-- `none` means that the arrival leaves the old join unchanged.
    Shared frames bypass the scan entirely. -/
def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) :=
  if fits : slots.size ≤ min old.size incoming.size then
    let merged := Thunk.mk fun _ => joinLive.bounded slots old incoming fits 0 false old (by omega)
    if withPtrEq old incoming (fun _ => merged.get matches .ok none) (by
      intro eq
      subst incoming
      simp [merged, Thunk.get, Thunk.mk, joinLive.bounded_eq, joinLive.scan_self]) then .ok none
    -- Binding this result shares the scan with the test of the inlined thunk.
    else do return ← merged.get
  else joinLive.scan slots old incoming 0 false old

/-- Both cursors implement the ascending slot walk, including its first conflict. -/
theorem joinLive_eq_scan : joinLive slots old incoming = joinLive.scan slots old incoming 0 false old := by
  unfold joinLive
  split
  · simp only [withPtrEq, Thunk.get, Thunk.mk, joinLive.bounded_eq, USize.toNat_zero]
    cases joinLive.scan slots old incoming 0 false old with
    | error _ => rfl
    | ok next => cases next <;> rfl
  · rfl

end Vive.Core.Check
