-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Rigid.Setup

/-! A generated rigid row has exactly the candidate
    reports and operation lists of the lexical judgment.
    A lexical candidate also entails success of the
    constraint generator itself. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open Conversions (models resolved)
open Occurrences.Rows (emitted emitted_eq annotated Report)
open ViveProofs.Parser (reads_bind)

variable {checker : BodyChecker} {w : Work} {t : NumericTemplate} {a : Ty}
variable (prep : prepare #[w] {} {} = .ok checker) (el : Explicit w t a) (form : Form a w)
include prep el form

theorem produces (s : Candidates w t a ds report) :
    ∃ row z, Parser.Reads (infer w) (init checker a) row z := by
  obtain ⟨⟨hs,source,_⟩,_⟩ := s
  have made := generates prep el form
  dsimp only at made
  cases run : infer w (init checker a) with
  | ok r z => exact ⟨r,z,run⟩
  | error err z =>
    rw [run] at made
    obtain ⟨σ,m⟩ := Finalization.inhabited checker.problem
    exact (made σ ((),hs) ds m (by rw [visible prep el m]; exact source)).elim

theorem generated {row : Inferred} (run : Parser.Reads (infer w) (init checker a) row z) :
    Ready z a ∧ z.env = {} ∧ row.work = w ∧ Generated z row = Candidates w t a := by
  let q := init checker a
  let src := policy w a
  let alts := Inference.Alternatives q (world q)
  have made := generates prep el form
  unfold Parser.Reads at run
  dsimp only at made
  rw [run] at made
  obtain ⟨cs,hs,h⟩ := made
  have hints : q.defaults = #[] := (fresh prep).noHints
  have empty_ : q.constraints = #[] := (fresh prep).noChecks
  have checks : z.constraints.toList = cs := by rw [h.move.checks,empty_]; rfl
  have rigid : z.binder? = some a := h.move.same.binder
  have unused : z.needs = {} := h.move.same.needs.trans (fresh prep).noRequirements
  have start : Ready z a := ⟨h.move.ready.valid,h.records.allocated hints h.scoped,rigid,unused⟩
  have model (σ) (m : Model z.store σ) : Model checker.problem.store σ := h.move.models m
  have sigs : z.signatures = q.signatures := h.move.same.signatures
  have hold (σ) (m : Model z.store σ) : row.work = w ∧
      Occurrences.Rows.Describes (catalog w t a) w (demands σ cs) (emitted z row σ) := by
    have seen := annotated (entrance prep el) (supported prep el form) (named prep) run h.move.checks m
    change row.work = w ∧ Occurrences.Rows.Describes (Occurrences.withDomains (destinations a) (world q σ).procedures)
      w (demands σ cs) (emitted q row σ) at seen
    rw [visible prep el (model σ m),←emitted_eq sigs] at seen
    exact seen
  obtain ⟨v,p⟩ := Finalization.inhabited z
  refine ⟨start,h.move.env.trans (env prep),(hold v p).1,?_⟩
  have projection (σ) (m : Model checker.problem.store σ) (uses) :
      resolved alts src (world q σ) () uses ↔ ∃ opts, Typing w t a opts uses ∧ Conversions.Selects (suggestions w t a) opts := by
    unfold resolved
    rw [visible prep el m,suggests prep el]
    rfl
  funext uses r
  apply propext
  constructor
  · rintro ⟨σ,sel,rfl,rfl⟩
    rw [checks]
    exact ⟨(projection σ (model σ sel.1) _).mp (h.chosen hints sel),(hold σ sel.1).2⟩
  · rintro ⟨src_,seen⟩
    obtain ⟨σ,m⟩ := Finalization.inhabited checker.problem
    obtain ⟨τ,n,_,_,eq⟩ := h.extends_ hints m ((projection σ m _).mpr src_)
    have knew := (hold τ n.1).2
    rw [eq] at knew
    exact ⟨τ,n,checks.symm ▸ eq,knew.unique seen⟩

theorem chosen_iff (legal : NumericRequirements.Legal d) (report : Report) :
    (∃ row z, Parser.Reads (infer w) (init checker a) row z ∧ fixed z row report d) ↔ Typed w t a report d := by
  have solved row z (h : Parser.Reads (infer w) (init checker a) row z) : fixed z row report d ↔ Typed w t a report d := by
    obtain ⟨start,types,source,alts⟩ := generated prep el form h
    rw [start.criterion legal,types,source,alts]
    rfl
  constructor
  · rintro ⟨row,z,h,closed⟩; exact (solved row z h).mp closed
  · intro ok
    obtain ⟨_,s⟩ := ok.source
    obtain ⟨row,z,h⟩ := produces prep el form s
    exact ⟨row,z,h,(solved row z h).mpr ok⟩

end ViveProofs.Inference.Bodies.Rigid
