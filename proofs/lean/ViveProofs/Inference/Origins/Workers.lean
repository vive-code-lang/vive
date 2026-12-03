-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Values
import ViveProofs.Scheduling.Scope.Elaboration

/-! Lexical visibility through consecutive launches and an optional foreground binding. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Vive.Surface.Concurrency (Worker)
open ViveProofs.Scheduling.Scope (Launch Leading Foreground Follows Acquired Prepared)

private theorem launch {w : Worker} (src : Covers r bs st) (shape : Launch group st w) :
    introduces r w.name ∧ All r (w.name :: bs) w.call ∧ nextScope bs st = w.name :: bs := by
  cases shape
  exact ⟨src.decl (by simp [declarations]),fun _ _ edge => src _ _ (.launch edge),rfl⟩

private theorem fore {w : Worker} (src : Covers r bs st) (shape : Foreground st w) :
    introduces r w.name ∧ All r bs w.call ∧ nextScope bs st = w.name :: bs := by
  cases shape
  exact ⟨src.decl (by simp [declarations]),src.input (by simp [inputs]),rfl⟩

theorem children (h : Leading group body jobs) (run : Acquired jobs q z) (before_ : Agrees r bs q) (all : Whole r bs body) :
    ∃ next, Agrees r next z ∧ Whole r next (body.drop jobs.length) := by
  induction h generalizing q bs with
  | nil | stop _ => cases run; exact ⟨_,before_,all⟩
  | more first rest ih =>
    cases run with
    | child bound eval tail =>
      obtain ⟨name,call,plus⟩ := launch all.head first
      have initial := (observation name).success bound before_
      have entered := (reads call _).success eval initial
      exact ih tail entered (plus ▸ all.tail)

theorem foreground {body : List Stmt} (h : Follows body.head? w) (run : Prepared w q z)
    (before_ : Agrees r bs q) (all : Whole r bs body) :
    ∃ next, Agrees r next z ∧ Whole r next (body.drop w.toList.length) := by
  cases run with
  | idle => exact ⟨_,before_,by simpa using all⟩
  | call expected eval bound =>
    obtain ⟨st,found,shape⟩ := (h _).mp rfl
    cases body with
    | nil => contradiction
    | cons x xs =>
      cases Option.some.inj found
      obtain ⟨name,call,plus⟩ := fore all.head shape
      have ready := (expected_ok _).success expected before_
      have checked := (reads call _).success eval ready
      have entered := (bind_at name).success bound checked
      exact ⟨_,entered,plus ▸ all.tail⟩

end ViveProofs.Inference.Origins
