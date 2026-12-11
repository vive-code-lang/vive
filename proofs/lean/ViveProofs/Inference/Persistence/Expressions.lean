-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Expressions
import ViveProofs.Inference.Persistence.Calls

/-! All six mutually recursive expression readers refine the incoming
    model on successful return, including places and nested calls. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration

local instance : Expressions.Steps Building := by
  constructor
  case defaultType => intros; exact Building.mk (Progress.fixed rfl rfl rfl rfl) rfl
  case branches => intro α; exact branches_keep
  case generate => exact generate_keeps
  all_goals intros
  all_goals change Preserving _
  all_goals simp only [infer_steps]

@[infer_steps] theorem bindOutcomeFields_keeps (t names v) : Preserving (bindOutcomeFields t names v) :=
  Expressions.bindOutcomeFields_relates t names v

@[infer_steps] theorem hostPath_keeps (e) : Preserving (hostPath e) :=
  Expressions.hostPath_relates typeOf_keeps e

@[infer_steps] theorem matchArmAnchor_keeps (names e) : Preserving (matchArmAnchor names e) :=
  Expressions.matchArmAnchor_relates typeOf_keeps names e

@[infer_steps] theorem matchResultAnchor_keeps (t ty arms) : Preserving (matchResultAnchor t ty arms) :=
  Expressions.matchResultAnchor_relates typeOf_keeps combine_keeps t ty arms

@[infer_steps] theorem projected_keeps (e expected v) : Preserving (projected e expected v) :=
  Expressions.projected_relates e expected v

theorem indexValue_keeps (e) {value} (h : Preserving value) : Preserving (indexValue e value) :=
  Expressions.indexValue_relates e h

theorem windowBound_keeps (env e) {value} (h : Preserving value) :
    Preserving (windowBound env e value) :=
  Expressions.windowBound_relates env e h

@[infer_steps] theorem expression_keeps (e ctx) : Preserving (expression e ctx) :=
  Expressions.expression e ctx

@[infer_steps] theorem place_keeps (e) : Preserving (place e) :=
  Expressions.place e

@[infer_steps] theorem hostCapture_keeps (e) : Preserving (hostCapture e) :=
  Expressions.capture e

end ViveProofs.Inference.Persistence
