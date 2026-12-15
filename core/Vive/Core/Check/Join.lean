-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Parents
import Vive.Core.Check.Live
import Vive.Core.Requirements.Structural

/-! Join two arrival states at a control-flow site. Equal slots preserve
    their identity. Different read loans retain their possible parents. -/
namespace Vive.Core.Check

def ownershipConflict (name : String) (old incoming : SlotState) : String :=
  let reason := s!"different ownership states for '{name}' at join"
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
  unless slot.canForget do throw (ownershipConflict slot.name old incoming)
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

/-- Each prior write precedes the cursor. Read the original state of
    the current slot from the accumulating frame. -/
private def joinLive.bounded (slots : Array Slot) (incoming : Live)
    (fits : slots.size ≤ incoming.size) (i : USize) (changed : Bool)
    (result : Live) (wide : slots.size ≤ result.size) : Result (Option Live) :=
  if h : i < slots.usize then do
    have inside : i.toNat < slots.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)
    match ← change? slots[i] slots.size result[i] incoming[i] with
    | none => bounded slots incoming fits (i+1) changed result wide
    | some v =>
      bounded slots incoming fits (i+1) true (result.uset i v (by omega)) (by simpa [Array.uset] using wide)
  else .ok (if changed then some result else none)
termination_by slots.usize.toNat - i.toNat
decreasing_by
  all_goals
    rw [joinLive.advance h]
    exact Nat.sub_succ_lt_self _ _ (USize.lt_iff_toNat_lt.mp h)

private theorem joinLive.bounded_eq {slots : Array Slot} {old incoming result : Live} {i : USize}
    {fits : slots.size ≤ incoming.size}
    (full : slots.usize.toNat = slots.size) (wide : slots.size ≤ result.size)
    (same : ∀ k (h : k < slots.size), i.toNat ≤ k → old[k]! = result[k]) :
    bounded slots incoming fits i changed result wide =
      scan slots old incoming i.toNat changed result := by
  induction i,changed,result,wide using bounded.induct slots incoming with
  | case1 i changed result wide h inside keep put =>
    rw [bounded, dif_pos h, scan, dif_pos inside, same _ inside (Nat.le_refl _),
      getElem!_pos incoming _ (by omega)]
    rw [advance h] at keep put
    simp only [Array.ugetElem_eq_getElem,bind,Except.bind]
    generalize change? _ _ _ _ = merged
    rcases merged with e | (_ | v)
    · rfl
    · exact keep fun k inside later => same k inside (by omega)
    · dsimp only
      rw [put]
      · simp [Array.uset,Array.set!,Array.setIfInBounds,Nat.lt_of_lt_of_le inside wide]
      · intro k inside later
        rw [same k inside (by omega)]
        exact (Array.getElem_set_ne (by omega) (by omega) (by omega)).symm
  | case2 _ _ _ _ h =>
    rw [bounded,dif_neg h,scan,dif_neg (by rwa [←full,←USize.lt_iff_toNat_lt])]

private theorem joinLive.scan_self (slots : Array Slot) (s : Live) (i : Nat) :
    scan slots s s i false s = .ok none := by
  rw [scan]
  split
  · simp [change?,absorbsArrival_iff,bind,Except.bind,scan_self slots s (i+1)]
  · rfl
termination_by slots.size - i

/-- The incoming machine size bounds both the incoming reads and the
    number of declarations visited by the cursor. -/
private def joinLive.merge (slots : Array Slot) (old incoming : Live) :=
  if fits : slots.size ≤ old.size ∧ slots.size ≤ incoming.usize.toNat then
    bounded slots incoming (Nat.le_trans fits.2 (Nat.mod_le ..)) 0 false old fits.1
  else scan slots old incoming 0 false old

private theorem joinLive.merge_eq : merge slots old incoming = scan slots old incoming 0 false old := by
  unfold merge
  split
  · rename_i fits
    exact bounded_eq (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits.2 incoming.usize.toNat_lt_size)) _
      (fun k _ _ => getElem!_pos old k _)
  · rfl

/-- `none` means that the arrival leaves the old join unchanged.
    Shared frames bypass the scan entirely. -/
def joinLive (slots : Array Slot) (old incoming : Live) : Result (Option Live) :=
  if withPtrEq old incoming (fun _ => joinLive.merge slots old incoming matches .ok none) (by
    intro eq
    subst incoming
    simp [joinLive.merge_eq,joinLive.scan_self]) then .ok none
  -- The bind shares the computed result with the unchanged test.
  else do return ← joinLive.merge slots old incoming

/-- Both cursors implement the ascending slot walk, including its first conflict. -/
theorem joinLive_eq_scan : joinLive slots old incoming = joinLive.scan slots old incoming 0 false old := by
  simp only [joinLive,withPtrEq,joinLive.merge_eq]
  cases joinLive.scan slots old incoming 0 false old with
  | error _ => rfl
  | ok next => cases next <;> rfl

end Vive.Core.Check
