-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Statements
import ViveProofs.Inference.Persistence.Expressions

/-! Signature slots retain their known types in statement bodies,
    including branch scopes, loops, task scopes and their suffixes. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Effects.Generation (Relates)

@[infer_steps] theorem annotated_keeps (t) : Preserving (annotated t) := by
  unfold annotated
  apply Relates.bind Relates.get
  intro q
  dsimp only
  apply Relates.bind Relates.get
  intro u
  split
  · exact Relates.pure _
  split <;> retains_types

@[infer_steps] theorem expected?_keeps (t) : Preserving (expected? t) := by
  unfold expected?
  retains_types

@[infer_steps] theorem outcome_keeps (e) : Preserving (outcome e) := by
  unfold outcome
  retains_types

theorem statement_keeps (st : Stmt) (prefix_ : Bool)
    (block : (xs : Array Stmt) → sizeOf xs < sizeOf st → Solve Bool)
    (h : ∀ xs lt, Preserving (block xs lt)) : Preserving (statement st prefix_ block) := by
  cases st
  case' ret s value => cases value
  all_goals unfold Elaboration.statement
  all_goals repeat' first
    | with_reducible apply branches_keep
    | with_reducible apply nested_keeps
    | retain_step

@[infer_steps] theorem statements_keep (xs : Array Stmt) (top : Bool) :
    Preserving (Elaboration.statements xs top) := by
  induction xs, top using Elaboration.statements.induct with
  | case1 xs top ih =>
    unfold Elaboration.statements
    apply Relates.bind
    · apply Relates.array_for'
      intro st mem state
      have step (cap : Bool) := statement_keeps st cap (fun body _ => Elaboration.statements body) (ih st mem)
      cases state
      retains_types
    · intro state
      retains_types

end ViveProofs.Inference.Persistence
