-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Step
import ViveProofs.Parser.Total.Diagnostics
import ViveProofs.Parser.Family.Outcomes

/-! Refusals in static expansion carry a located syntax diagnostic
    for the input path. A final EOF token suffices, including through
    substitution of arbitrary symbols from a visible code group. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (region)

def Result (path : String) : Except String α → Prop
  | .ok _ => True
  | .error msg => Total.Diagnostic path msg

theorem Result.failure (ok : Result path a) (e : a = .error msg) : Total.Diagnostic path msg := by
  rw [e] at ok
  exact ok

theorem Result.bind {p : Except String α} {k : α → Except String β}
    (ok : Result path p) (after : ∀ a, p = .ok a → Result path (k a)) : Result path (p >>= k) := by
  cases p with
  | error msg => exact ok
  | ok value => exact after value rfl

private theorem failure (site : Site) (detail : String) :
    Result path (failAt path site "S_SYNTAX" detail : Except String α) :=
  ⟨site,"S_SYNTAX",detail,by simp [Total.Code],rfl⟩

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
    Result path (Pass.finish (Frame.familyHeader (some codes)) {path,tokens:=ts,pos:=i}) := by
  let s : Cursor := {path,tokens:=ts,pos:=i}
  have source := (Family.ends (some codes) (base:=s) term).start
  cases read : Pass.finish (Frame.familyHeader (some codes)) s with
  | ok r => trivial
  | error e => exact source.failure read

theorem checked_header (term : EndMarker ts) : Result path (Frame.Logical.Static.read codes path ts i) := by
  unfold Frame.Logical.Static.read
  split
  · dsimp only
    split
    · trivial
    · trivial
    · exact (failure _ _).bind (by intros; trivial)
  · simp only [pure_bind]
    exact (family term).bind (by rintro ⟨_,_⟩ _; trivial)

theorem checked_region (path ts anchor first) : Result path (region path ts anchor first) := by
  unfold region
  split
  · exact (failure _ _).bind (by intros; trivial)
  · trivial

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

open scoped Vive.Analysis.ResultOrder
open Lean.Order

theorem Result.defined {α : Type} {r : Except String α} (ok : Result path r) : r ≠ (⊥ : Except String α) := by
  have low := bot_le (Except.error "" : Except String α)
  change FlatOrder.rel (b:=Except.error "") (⊥ : Except String α) _ at low
  intro bad
  rw [←bad] at low
  cases low <;> exact (ok.failure rfl).nonempty rfl

end ViveProofs.Parser.Layout.Static
