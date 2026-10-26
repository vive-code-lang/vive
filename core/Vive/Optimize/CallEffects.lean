import Vive.Optimize.Constants

namespace Vive.Optimize.CallEffects

open System Language

/-- A checked call can replace its argument rows. Every row in the caller's
saved suffix returns at the same slot, including its owner epoch and cells. -/
structure PreservesSuffix (width : Nat) (before after : State) : Prop where
  row : ∀ i, width ≤ i → after[i]? = before[i]?

/-- `Constants.checkedCall` constructs this call edge from the runtime split,
join and the callee's represented bank territory on either return arm. -/
theorem fromCall (returned : Constants.Advance (.call cut callee yes no) before dst after) :
    PreservesSuffix cut.1.1 before after := by
  cases returned with
  | call _ argWidth retWidth =>
    constructor
    intro slot retained
    rw [List.getElem?_append_right (retWidth ▸ retained),
        List.getElem?_append_right (argWidth ▸ retained), retWidth, argWidth]

def retainsArg (width : Nat) : Arg → Bool
  | .lit _ => true
  | .reg i => width ≤ i

theorem PreservesSuffix.word (frame : PreservesSuffix width before after) (stable : width ≤ i) :
    getWord? after i = getWord? before i := by rw [getWord?, getWord?, frame.row i stable]

theorem PreservesSuffix.arg (frame : PreservesSuffix width before after) (stable : retainsArg width a) :
    a.eval after = a.eval before := by
  cases a with
  | lit => rfl
  | reg i => exact frame.word (of_decide_eq_true stable)

theorem PreservesSuffix.read (frame : PreservesSuffix width before after) (owner : width ≤ slot)
    (index : retainsArg width i) :
    (do let r ← after[slot]?; r.read? (← i.eval after).toNat) =
    (do let r ← before[slot]?; r.read? (← i.eval before).toNat) := by
  rw [frame.row slot owner, frame.arg index]

end Vive.Optimize.CallEffects
