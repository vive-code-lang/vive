-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.PlainGroups
import Vive.Core.Check.Flow.Lending

/-! An ordinary call writes the advertised slot state at each actual
    in formal order. Window preflight is joined by the outer walk. -/
namespace Vive.Core.Check.Flow

open Result
open Typing (Env Roots Described callFrame capturesBoth captureStep issued formalRoots)

private theorem loan_eq {a b : Roots} (same : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try contradiction
  case exact.exact x a y b =>
    change (x == y && a == b) = true at same
    simp_all
  case product.product x a y b =>
    change (x == y && a == b) = true at same
    simp_all
  case alternatives.alternatives x y xs u v vs =>
    change (x == u && (y == v && xs == vs)) = true at same
    simp_all

theorem Parents.lend (h : Parents c g) (input : Typing.InputLaw c.program.records d formal)
    (arity : args.length = d.args.length) (named : formal.origins = some ns)
    (hit : callLoan c s available d args i formal ns = .ok v) :
    ∃ roots, formalRoots d args formal = some roots ∧ v = issued g i roots := by
  unfold callLoan at hit
  obtain ⟨roots,found,hit⟩ := bind_ok hit
  have formal_ := formal_origins input arity named found
  refine ⟨roots,formal_,?_⟩
  dsimp only at hit
  by_cases plain : (formal.ty.scopedRoots? c.program.records).isNone
  · simp only [if_pos plain,bind_pure] at hit
    have used := h.borrow hit
    rw [formal_union (input.product (Option.isNone_iff_eq_none.mp plain)) formal_] at used
    exact used
  simp only [if_neg plain,pure_bind] at hit
  split at hit <;> try contradiction
  rename_i actual eq
  obtain ⟨own,declared,hit⟩ := bind_ok hit
  by_cases ne : own != roots
  · simp only [if_pos ne] at hit
    contradiction
  simp only [if_neg ne,pure_bind] at hit
  have same := loan_eq (show (own == roots) = true by simpa [bne] using ne)
  have target := h.named i actual own eq declared
  rw [same] at target
  have issued_ : issued g i roots = .loan roots := by simp [issued,target]
  rw [issued_]
  repeat' first | exact (Except.ok.inj hit).symm | obtain ⟨_,_,hit⟩ := bind_ok hit | split at hit

private theorem empty_capture (h : Described rs d) (mem : slot ∈ d.args) (no : slot.origins = none) :
    captureStep g d args ok f (i,slot) =
      if slot.ty.isBorrowed then f else mark f i (d.liveOnExit ok slot) := by
  unfold captureStep
  rw [h.retained.capture mem no]
  cases slot.ty.isBorrowed <;> rfl

private theorem named_capture (hit : formalRoots d args slot = some roots) :
    captureStep g d args ok f (i,slot) =
      if d.liveOnExit ok slot then f.set! i (issued g i roots) else mark f i false := by
  unfold captureStep Typing.capture
  simp only [hit]
  cases d.liveOnExit ok slot <;> rfl

theorem Parents.produces (h : Parents c g) (bound : ∀ d, findProc c.program name = .ok d →
    Described c.program.records d ∧ args.length = d.args.length) :
    Ensures (fun out => ∃ d, findProc c.program name = .ok d ∧
      out = (callFrame g s d args true,callFrame g s d args false))
      (transfer c pc held s (.call name ts args windows)) := by
  dsimp only [transfer]
  apply Edits.with_result; intro _ _
  apply Edits.with_result; intro d lookup
  obtain ⟨law,arity⟩ := bound d lookup
  apply Edits.through (mid := (· = (args.zip d.args).foldl (capturesBoth g d args) ⟨s,s⟩))
  · apply Plain.loop_success
    rintro ⟨i,slot⟩ mem ⟨no,yes⟩
    have formal : slot ∈ d.args := (List.of_mem_zip mem).2
    dsimp only
    apply Edits.with_result; intro _ _
    apply Edits.with_result; intro _ _
    cases roots : slot.origins
    · simp only [capturesBoth,empty_capture law formal roots]
      cases borrows : slot.ty.isBorrowed <;> simp only [borrows,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      all_goals repeat' first
        | exact Edits.failed
        | apply Edits.out
        | apply Edits.with_result; intro _ _
        | rfl
        | split
    rename_i o
    apply Edits.with_result; intro result hit
    obtain ⟨v,root,rfl⟩ := h.lend (law _ formal) arity roots hit
    simp only [capturesBoth,named_capture root]
    exact Edits.out rfl
  intro row eq
  rw [Typing.capturesBoth_eq] at eq
  cases eq
  exact Edits.out ⟨d,lookup,rfl⟩

end Vive.Core.Check.Flow
