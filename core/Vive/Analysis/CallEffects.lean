-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Arg
import Vive.Model.Optimization.Execution

namespace Vive.Analysis.CallEffects

open Model.Optimization System Language
open Core.IR.Arg (onRegister)

/-- The operand keeps its value if every slot it reads survives the step. -/
theorem arg_unchanged (test : onRegister kept a) (stable : ∀ j, kept j → y[j]? = x[j]?) :
    a.eval y = a.eval x := by
  cases a with
  | lit => rfl
  | reg j => simp [Vive.Core.IR.Arg.eval, getWord?, stable j test]

/-- A checked call can replace its argument rows. Every row in the caller's
saved suffix returns at the same slot, including its owner epoch and cells. -/
structure PreservesSuffix (width : Nat) (before after : State) : Prop where
  row : ∀ i, width ≤ i → after[i]? = before[i]?

theorem PreservesSuffix.append {args returned saved : State}
    (aw : args.length = width) (rw : returned.length = width) :
    PreservesSuffix width (args ++ saved) (returned ++ saved) := by
  constructor
  intro slot retained
  rw [List.getElem?_append_right (rw ▸ retained),
      List.getElem?_append_right (aw ▸ retained), rw, aw]

/-- `checkedCall` constructs this edge on either return arm. -/
theorem fromCall (returned : Advance (.call cut callee yes no) before dst after) :
    PreservesSuffix cut.1.1 before after := by
  cases returned with
  | call _ aw rw => exact .append aw rw

def retainsArg (width : Nat) := onRegister (width ≤ ·)

theorem PreservesSuffix.word (frame : PreservesSuffix width before after) (stable : width ≤ i) :
    getWord? after i = getWord? before i := by rw [getWord?, getWord?, frame.row i stable]

theorem PreservesSuffix.arg (frame : PreservesSuffix width before after) (stable : retainsArg width a) :
    a.eval after = a.eval before :=
  arg_unchanged stable fun i h => frame.row i (of_decide_eq_true h)

theorem PreservesSuffix.read (frame : PreservesSuffix width before after) (owner : width ≤ slot)
    (index : retainsArg width i) :
    (do let r ← after[slot]?; r.read? (← i.eval after).toNat) =
    (do let r ← before[slot]?; r.read? (← i.eval before).toNat) := by
  rw [frame.row slot owner, frame.arg index]

/-- Whole slots outside the instruction's write footprint retain their contents. -/
structure Preserves (writes : List Nat) (before after : State) : Prop where
  row : ∀ i, i ∉ writes → after[i]? = before[i]?

def keeps (writes : List Nat) := onRegister (!writes.contains ·)

theorem Preserves.untouched (frame : Preserves writes x y) (i : Nat) (kept : !writes.contains i) :
    y[i]? = x[i]? :=
  frame.row i (by simpa [List.contains_iff_mem] using kept)

theorem Preserves.arg (frame : Preserves writes x y) (stable : keeps writes a) :
    a.eval y = a.eval x :=
  arg_unchanged stable frame.untouched

theorem PreservesSuffix.frame (frame : PreservesSuffix width x y) : Preserves (List.range width) x y :=
  ⟨fun i h => frame.row i (Nat.le_of_not_gt fun lt => h (List.mem_range.mpr lt))⟩

end Vive.Analysis.CallEffects
