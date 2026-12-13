-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Elements
import ViveProofs.Parser.Layout.Static.Reader

/-! The production static expansion has a defined result for any
    scope and EOF-terminated input, including malformed directives.
    Recursion through a template decreases its token count. The
    enclosing walk advances to a strictly later token. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical (expandStatic)
open Vive.Surface.Frame.Logical.Static (expand walk Level)
open Lean.Order
open scoped Vive.Analysis.ResultOrder

private def Prior (path : String) (n : Nat) :=
  ∀ {codes} {ts : Array Token}, ts.size < n → EndMarker ts → Result path (expand codes path ts)

private theorem copied (s : Selected codes path ts i (.family f) first body) (term : EndMarker ts)
    (prior : Prior path ts.size) :
    Result path (copy codes path (pattern ts i levels f first body codes.sites) acc row) := by
  let p := pattern ts i levels f first body codes.sites
  let bound := Frame.bindRow p.selection.names row.1 (Frame.RowBinding.dedent (Frame.rowTemplate p.source) p.shift) (p.selection.origins row.2) p.sources
  have spec : p.Binds row bound := Template.row_iff.mp rfl
  have small := s.smaller spec
  have marker : EndMarker (bound.push ts.back!) := by simp [EndMarker,term.back]
  exact (prior small marker).bind (by intros; trivial)

private theorem checked (term : EndMarker ts) (prior : Prior path ts.size)
    (i : Nat) (levels : List Level) (acc : Array Token) : Result path (walk codes path ts i levels acc) := by
  have follow (live : i+1 < ts.size) {j} (go : i < j) (levels) (acc) := checked (codes:=codes) term prior j levels acc
  by_cases live : i+1 < ts.size
  · by_cases at_ : At ts i
    · rw [command live at_]
      apply (checked_header term).bind
      rintro ⟨kind,first⟩ head
      apply (checked_area _ _ _ _).bind
      intro body area
      have selected : Selected codes path ts i kind first body :=
        ⟨live,at_,header_iff.mp head,area_iff.mp area⟩
      obtain ⟨start,more,_⟩ := selected.bounds
      have skip := Nat.lt_of_lt_of_le start more
      cases kind with
      | condition test =>
        apply (checked_choose ..).bind
        intro b _
        cases b
        · exact follow live skip _ _
        · exact follow live start _ _
      | family f =>
        exact (checked_rows _ (fun _ _ => copied selected term prior) f.rows.zipIdx acc).bind
          (fun next_ _ => follow live skip _ next_)
    · rw [plain live at_]
      exact (Elements.outcomes ..).bind (fun _ _ => follow live (rowEnd_progress live) _ _)
  · rw [finish (Nat.le_of_not_lt live)]
    trivial
termination_by ts.size - i
decreasing_by omega

private theorem selected (ts : Array Token) (term : EndMarker ts) : Result path (expand codes path ts) := by
  have earlier : Prior path ts.size := by
    intro _ ts _ ended
    exact selected ts ended
  rw [start]
  split
  · exact checked term earlier 0 [] #[]
  · trivial
termination_by ts.size

theorem outcomes (term : EndMarker ts) : Result path (expandStatic codes path ts) := selected ts term

theorem defined (term : EndMarker ts) : expandStatic codes path ts ≠ ⊥ := (outcomes term).defined

theorem results (term : EndMarker ts) :
    (∃ out, Expansion codes path ts out) ∨
    (∃ msg, expandStatic codes path ts = .error msg ∧ Total.Diagnostic path msg) := by
  cases read : expandStatic codes path ts with
  | ok out => exact .inl ⟨out,expand_iff.mp read⟩
  | error msg => exact .inr ⟨msg,rfl,(outcomes term).failure read⟩

end ViveProofs.Parser.Layout.Static
