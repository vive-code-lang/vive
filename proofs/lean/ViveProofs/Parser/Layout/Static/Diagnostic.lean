-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Step
import ViveProofs.Parser.Layout.Static.BindingResult
import ViveProofs.Parser.Family.Outcomes

/-! Refusals in static expansion carry a located syntax diagnostic
    for the input path. A final EOF token suffices, including through
    substitution of arbitrary symbols from a visible code group. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (region)

export Total (Result)

private theorem family (term : EndMarker ts) :
    Result path (Pass.finish (Frame.familyHeader (some codes) splice) {path,tokens:=ts,pos:=i}) := by
  let s : Cursor := {path,tokens:=ts,pos:=i}
  have source := (Family.ends (some codes) splice (base:=s) term).start
  cases read : Pass.finish (Frame.familyHeader (some codes) splice) s with
  | ok r => trivial
  | error e => exact source.failure read

theorem selector_marker (term : EndMarker ts) (i) : EndMarker (Frame.Logical.selectorView ts i).tokens := by
  unfold Frame.Logical.selectorView
  simp only [Id.run]
  repeat' first | exact term | split
  unfold EndMarker at *
  simp_all

theorem checked_header (term : EndMarker ts) : Result path (read codes path ts i) := by
  rw [read, Frame.Logical.Static.read]
  apply Total.Result.bind
  · unfold Frame.FamilyDirective.requireLexical
    dsimp only
    split <;> split <;> first | trivial | exact Total.Result.syntaxError _ _
  intro _ _
  dsimp only
  split
  · exact (bindingResult _ path (Frame.Logical.selectorView ts i).tokens (Frame.Logical.selectorView ts i).start).bind (by rintro ⟨_,_,_⟩ _; trivial)
  simp only [pure_bind]
  split
  · apply (atLineResult ..).bind
    rintro ⟨n,_⟩ _
    dsimp only [Frame.StaticWord.Constant.condition]
    split
    · trivial
    · exact (Total.Result.syntaxError _ _).bind (by intros; trivial)
  split
  · trivial
  · apply (family (selector_marker term i)).bind
    rintro ⟨_,_⟩ _
    split
    · trivial
    · exact Total.Result.syntaxError _ _

theorem checked_choose (path head i levels test) :
    Result path (Frame.Logical.Static.choose path head i levels test) := by
  cases test with
  | some _ => trivial
  | none =>
    unfold Frame.Logical.Static.choose Frame.StaticWord.otherwise
    dsimp only
    split
    · trivial
    · exact Total.Result.syntaxError ..

theorem checked_region (path ts anchor first) : Result path (region path ts anchor first) := by
  unfold region
  split
  · exact (Total.Result.syntaxError _ _).bind (by intros; trivial)
  · trivial

theorem checked_area (codes path ts i first) : Result path (Frame.Logical.Static.area codes path ts i first) := by
  unfold Frame.Logical.Static.area
  split
  · trivial
  · exact checked_region ..

theorem checked_rows (f : α → β → Except String α) (each : ∀ acc row, Result path (f acc row))
    (rows : List β) (acc) : Result path (rows.foldlM f acc) := by
  induction rows generalizing acc with
  | nil => trivial
  | cons row rest ih =>
    rw [List.foldlM_cons]
    exact (each _ _).bind fun x _ => ih x

end ViveProofs.Parser.Layout.Static
