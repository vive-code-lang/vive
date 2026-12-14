-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import ViveProofs.CoreSyntax.Call.Supplied

/-! Expansion of a physical operand cut. Preserve the introducer and
    suffix separately so the operands of the call can reuse a keyword
    spelling. The word projection agrees with the lexical expansion. -/
namespace ViveProofs.CoreSyntax.Layouts
open Vive.Frontend.Layouts (bindArguments bindInputs bindPrefix supplied? bindWords)
open Vive.Source (SuppliedCall)
open Call.Supplied (raw body)
open Header (bind_iff)

def operand (w : String) := !["->","else","?"].contains w

def Produced (frames : Vive.Frontend.Layouts.Scope) (names : Option String) (label : Option String)
    (words : List String) (c : SuppliedCall) :=
  c.label = label ∧ ∃ rest before_, words = c.mode.word :: c.target :: rest ∧
    Cut operand rest before_ c.suffix ∧ (before_.head? == some "with") = c.marked ∧
    before_.any (·.startsWith "%") ∧ bindArguments frames names (if c.marked then before_.drop 1 else before_) = .ok c.args

theorem produced (ok : supplied? frames names label ws = .ok (some c)) : Produced frames names label ws c := by
  simp only [supplied?,Vive.Source.hasMarker] at ok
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
          refine ⟨rfl,rest,pre,?_,cut_iff.mp split_,rfl,has,h⟩
          simp only [Call.Supplied.recognized found]
        · simp [has,pure,Except.pure] at ok
    · cases ok
  · cases ok

theorem supplied_iff : supplied? fs ns label ws = .ok (some c) ↔ Produced fs ns label ws c := by
  refine ⟨produced,?_⟩
  rintro ⟨lab,rest,pre,rfl,split_,flag,has,inputs⟩
  have span := split_.read
  unfold operand at span
  simp only [supplied?,Vive.Source.hasMarker,Call.Supplied.read_mode,span,has,if_true,pure_bind,flag,inputs,←lab]
  rfl

private theorem marked (fs ns rest) : bindArguments fs ns ("with" :: rest) =
    (bindArguments fs ns rest).map ("with" :: ·) := by
  have no : ¬"with".startsWith "%" := by simp [Text.startsWith_iff,String.toList]
  have same : Vive.Source.frameMarker fs.names "with" = "with" := by
    simp [Vive.Source.frameMarker,show ¬Vive.Source.hasMarker "with" '%' from no]
  rw [bindArguments,Vive.FrameSyntax.cutTokens,List.flatMapM_cons,same,Vive.FrameSyntax.cutPart,
      if_neg no,pure_bind,pure_bind]
  change (do let xs ← bindArguments fs ns rest; return "with" :: xs) = _
  cases bindArguments fs ns rest <;> rfl

theorem Produced.spelling (h : Produced fs ns label ws c) : bindWords fs ns ws = .ok (body c) := by
  obtain ⟨_,rest,before_,rfl,split_,flag,_,expand⟩ := h
  have mode := Call.direct_iff.mpr (Call.Supplied.direct c.mode)
  have extent : bindArguments fs ns before_ = .ok (raw c) := by
    unfold raw
    cases keep : c.marked
    · simpa [keep] using expand
    · have head_ : before_.head? = some "with" := eq_of_beq (flag.trans keep)
      obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp head_
      simp [keep] at expand
      simp [marked,expand,Except.map]
  have span := split_.read
  unfold operand at span
  simp only [bindWords,bindInputs,mode,if_true,bindPrefix,span,extent]; rfl

end ViveProofs.CoreSyntax.Layouts
