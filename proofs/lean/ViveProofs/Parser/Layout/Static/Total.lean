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
  ∀ {pending codes} {ts : Array Token}, ts.size < n → EndMarker ts → Result path (expand pending codes path ts)

private theorem copied (s : Selected codes path ts i (.family f) first body) (term : EndMarker ts)
    (prior : Prior path ts.size) :
    Result path (copy codes path (pattern pending ts i levels f first body codes) acc row) := by
  let p := pattern pending ts i levels f first body codes
  let bound := (p.bind row).1
  have spec : p.Binds row bound := p.bind_iff.mp rfl
  have small := s.smaller spec
  have marker : EndMarker (bound.push ts.back!) := by simp [EndMarker,term.back]
  exact (prior small marker).bind (by intros; trivial)

private theorem checkedNames (pending codes path ts first last) :
    Result path (Frame.Logical.Static.issuedNames pending codes path ts first last) := by
  unfold Frame.Logical.Static.issuedNames
  split
  · exact ⟨_,"S_SYNTAX",_,by simp [Total.Code],rfl⟩
  · trivial

private theorem checked (term : EndMarker ts) (prior : Prior path ts.size)
    (i : Nat) (levels : List Level) (acc : Array Token) : Result path (walk pending codes path ts i levels acc) := by
  have follow (live : i+1 < ts.size) {j} (go : i < j) (levels) (acc) := checked (pending:=pending) (codes:=codes) term prior j levels acc
  by_cases live : i+1 < ts.size
  · by_cases at_ : At ts i
    · rw [command live at_]
      apply (checkedNames ..).bind
      intro _ _
      apply (checked_header term).bind
      rintro ⟨kind,first⟩ head
      apply (checked_area _ _ _ _ _).bind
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
        exact (checked_rows _ (fun _ _ => copied selected term prior) f.rows.toList.zipIdx acc).bind
          (fun next_ _ => follow live skip _ next_)
    · rw [plain live at_]
      apply (checkedNames ..).bind
      intro _ _
      exact (Elements.outcomes ..).bind (fun _ _ => follow live (rowEnd_progress live) _ _)
  · rw [finish (Nat.le_of_not_lt live)]
    trivial
termination_by ts.size - i
decreasing_by omega

private theorem selected (ts : Array Token) (term : EndMarker ts) : Result path (expand pending codes path ts) := by
  let input := Frame.Logical.Static.boundInputs pending codes ts
  have bounds := boundInputs_bounds pending codes ts
  have marker : EndMarker input.2 := by simpa only [input,EndMarker,bounds.2] using term
  have earlier : Prior path input.2.size := by
    intro _ _ inner lt ended
    have : inner.size < ts.size := Nat.lt_of_lt_of_le lt bounds.1
    exact selected inner ended
  rw [start]
  dsimp only
  split
  · exact checked marker earlier 0 [] #[]
  · have valid := checkedNames input.1 codes path input.2 0 input.2.size
    cases h : Frame.Logical.Static.issuedNames input.1 codes path input.2 0 input.2.size with
    | ok _ => trivial
    | error msg => exact valid.failure h
termination_by ts.size

theorem outcomes (term : EndMarker ts) : Result path (expandStatic codes path ts) := selected ts term

theorem defined (term : EndMarker ts) : expandStatic codes path ts ≠ ⊥ := (outcomes term).defined

theorem results (term : EndMarker ts) :
    (∃ out, Expansion none codes path ts out) ∨
    (∃ msg, expandStatic codes path ts = .error msg ∧ Total.Diagnostic path msg) := by
  cases read : expandStatic codes path ts with
  | ok out => exact .inl ⟨out,expand_iff.mp read⟩
  | error msg => exact .inr ⟨msg,rfl,(outcomes term).failure read⟩

end ViveProofs.Parser.Layout.Static
