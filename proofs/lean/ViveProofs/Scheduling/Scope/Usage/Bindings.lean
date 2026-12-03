-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Expressions
import ViveProofs.Scheduling.Scope.Usage.Control
import ViveProofs.Scheduling.Scope.Elaboration

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open scoped ViveProofs.Scheduling.Scope.Usage

@[usage_steps] theorem annotated_still (t) : Still (annotated t) keep := by
  unfold annotated
  apply Checks.before Still.get
  intro q
  dsimp only
  apply Checks.before Still.get
  intro u
  split
  · exact Still.pure _
  split <;> preserve

@[usage_steps] theorem annotation_still (ann) : Still (expected? ann) keep := by
  unfold expected?
  preserve

theorem expr (e ctx) : Checks (ofExpr e) (Elaboration.expression e ctx) false := (expression e ctx).forget

theorem captures (e) : Checks (ofExpr e) (hostCapture e) false := by
  unfold hostCapture
  repeat' first | exact (place e).forget | usage_step

theorem beforeMatch (e) : Checks (ofExpr e) (outcome e) false := by
  unfold outcome
  repeat' first | exact expr e _ | usage_step

theorem Follows.retains (h : Follows keep idle s t) (well : entered s) : owed s = owed t := by
  funext name
  simpa using (h.history well).counts (ns := []) (e := .next) ⟨rfl,rfl⟩ (.inr (.inl rfl)) name

/-- The statement reader with its production recursive callback. -/
abbrev check (st : Stmt) (capturing : Bool) :=
  Elaboration.statement st capturing (fun xs _ => Elaboration.statements xs)

abbrev Bodies (st : Stmt) :=
  ∀ xs, sizeOf xs < sizeOf st → Controls (ofBlock xs) (Elaboration.statements xs)

theorem abort_statement {k : α → Solve β} : Checks p (atSite s code msg >>= k) false := by
  constructor
  intro _ _ _ ok
  cases ok

scoped macro "statement_step" : tactic => `(tactic|
  first
    | with_reducible exact abort_statement
    | with_reducible apply expr
    | with_reducible apply captures
    | with_reducible apply beforeMatch
    | test_position
    | usage_step)

end ViveProofs.Scheduling.Scope.Usage
