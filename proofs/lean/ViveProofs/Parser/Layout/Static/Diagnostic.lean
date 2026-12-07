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

/-- Both the optional negation and the selected flag token are inside
    the array, including when the header stops at the final marker. -/
theorem condition_bounds (term : EndMarker ts) (live : i+1 < ts.size) (kw : ts[i+1]!.text = "if") :
    i+2 < ts.size ∧ FlagIndex ts i < ts.size := by
  have available := term.before live (by simp [kw])
  refine ⟨available,?_⟩
  unfold FlagIndex
  by_cases neg : Negated ts i
  · rw [if_pos neg]
    have bang : ts[i+2]!.text = "!" := beq_iff_eq.mp neg
    exact term.before available (by simp [bang])
  · rw [if_neg neg]
    exact available

private theorem family (term : EndMarker ts) :
    Result path (Pass.finish (Frame.familyHeader (some codes) splice) {path,tokens:=ts,pos:=i}) := by
  let s : Cursor := {path,tokens:=ts,pos:=i}
  have source := (Family.ends (some codes) splice (base:=s) term).start
  cases read : Pass.finish (Frame.familyHeader (some codes) splice) s with
  | ok r => trivial
  | error e => exact source.failure read

theorem checked_header (term : EndMarker ts) : Result path (Frame.Logical.Static.read codes path ts i) := by
  unfold Frame.Logical.Static.read
  dsimp only
  split
  · exact (bindingResult path ts i).bind (by rintro ⟨_,_,_⟩ _; trivial)
  simp only [pure_bind]
  split
  · split
    · trivial
    · trivial
    · split
      · trivial
      · exact Total.Result.syntaxError _ _
  · exact (family term).bind (by rintro ⟨_,_⟩ _; trivial)

theorem checked_region (path ts anchor first) : Result path (region path ts anchor first) := by
  unfold region
  split
  · exact (Total.Result.syntaxError _ _).bind (by intros; trivial)
  · trivial

theorem checked_area (path ts i first) : Result path (Frame.Logical.Static.area path ts i first) := by
  unfold Frame.Logical.Static.area
  split
  · trivial
  · exact checked_region ..

private theorem checked_fold (f : α → β → Except String α) (each : ∀ acc row, Result path (f acc row))
    (rows : List β) (acc) : Result path (rows.foldlM f acc) := by
  induction rows generalizing acc with
  | nil => trivial
  | cons row rest ih =>
    rw [List.foldlM_cons]
    exact (each _ _).bind fun x _ => ih x

theorem checked_rows (f : α → β → Except String α) (each : ∀ acc row, Result path (f acc row))
    (rows : Array β) (acc) : Result path (rows.foldlM f acc) := by
  rw [←Array.foldlM_toList]
  exact checked_fold f each rows.toList acc

end ViveProofs.Parser.Layout.Static
