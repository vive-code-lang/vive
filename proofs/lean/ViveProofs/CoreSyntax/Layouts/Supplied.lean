-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import ViveProofs.CoreSyntax.Call.Supplied

/-! Expansion of a physical operand cut. Preserve the introducer and
    suffix separately so the operands of the call can reuse a keyword
    spelling. The word projection agrees with the lexical expansion. -/
namespace ViveProofs.CoreSyntax.Layouts
open Vive.Frontend.Layouts (bindArguments bindInputs bindPrefix supplied? bindWords)
open Vive.Source (SuppliedCall)
open Call.Supplied (body)
open Header (bind_iff)

abbrev operand := operandWord

def Produced (frames : Vive.Frontend.Layouts.Scope) (names : Option String) (label : Option String)
    (words : List String) (c : SuppliedCall) :=
  c.label = label ∧ ∃ rest before_, words = c.mode.word :: c.target :: rest ∧
    Cut operand rest before_ c.suffix ∧
    before_.any (·.startsWith "%") ∧ bindArguments frames names before_ = .ok c.args

theorem hasFrameMarker_eq (ws : List String) :
    Vive.Frontend.Layouts.hasFrameMarker ws = ws.any (Vive.Source.hasMarker · '%') := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [Vive.Frontend.Layouts.hasFrameMarker,ih]

theorem produced (ok : supplied? frames names label ws = .ok (some c)) : Produced frames names label ws c := by
  simp only [supplied?,hasFrameMarker_eq,Vive.Source.hasMarker] at ok
  split at ok
  · rename_i op target rest
    split at ok
    · rename_i mode found
      cases split_ : rest.span operand with
      | mk pre suffix =>
        unfold operand at split_
        rw [split_] at ok
        by_cases has : pre.any (·.startsWith "%")
        · simp only [has,if_true,pure_bind] at ok
          obtain ⟨expanded,h,ok⟩ := bind_iff.mp ok
          cases ok
          refine ⟨rfl,rest,pre,?_,cut_iff.mp split_,has,h⟩
          simp only [Call.Supplied.recognized found]
        · simp [has,pure,Except.pure] at ok
    · cases ok
  · cases ok

theorem supplied_iff : supplied? fs ns label ws = .ok (some c) ↔ Produced fs ns label ws c := by
  refine ⟨produced,?_⟩
  rintro ⟨lab,rest,pre,rfl,split_,has,inputs⟩
  have span := split_.read
  unfold operand at span
  simp only [supplied?,hasFrameMarker_eq,Vive.Source.hasMarker,Call.Supplied.read_mode,span,has,if_true,pure_bind,inputs,←lab]
  rfl

theorem Produced.spelling (h : Produced fs ns label ws c) : bindWords fs ns ws = .ok (body c) := by
  obtain ⟨_,rest,before_,rfl,split_,_,expand⟩ := h
  have mode := Call.direct_iff.mpr (Call.Supplied.direct c.mode)
  have span := split_.read
  unfold operand at span
  simp only [bindWords,bindInputs,mode,if_true,bindPrefix,span,expand]; rfl

end ViveProofs.CoreSyntax.Layouts
