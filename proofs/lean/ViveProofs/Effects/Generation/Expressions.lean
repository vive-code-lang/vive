-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Expressions
import ViveProofs.Effects.Generation.Application

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration

local instance : Inference.Expressions.Steps (fun q z => Change q z False) := by
  constructor
  case defaultType => intros; exact Change.fixed rfl rfl
  case branches => intro α; exact branches_no_scope
  case generate => exact generate_records
  all_goals intros
  all_goals change Records False _
  all_goals simp only [effect_steps]

@[effect_steps] theorem bindOutcomeFields_records (t names v) : Records False (bindOutcomeFields t names v) :=
  Inference.Expressions.bindOutcomeFields_relates t names v

@[effect_steps] theorem hostPath_records (e) : Records False (hostPath e) :=
  Inference.Expressions.hostPath_relates typeOf_records e

@[effect_steps] theorem matchArmAnchor_records (names e) : Records False (matchArmAnchor names e) :=
  Inference.Expressions.matchArmAnchor_relates typeOf_records names e

@[effect_steps] theorem matchResultAnchor_records (t ty arms) : Records False (matchResultAnchor t ty arms) :=
  Inference.Expressions.matchResultAnchor_relates typeOf_records combine_records t ty arms

@[effect_steps] theorem projected_records (e expected v) : Records False (projected e expected v) :=
  Inference.Expressions.projected_relates e expected v

theorem indexValue_records (e) {value} (h : Records False value) : Records False (indexValue e value) :=
  Inference.Expressions.indexValue_relates e h

theorem windowBound_records (env e) {value} (h : Records False value) :
    Records False (windowBound env e value) :=
  Inference.Expressions.windowBound_relates env e h

@[effect_steps] theorem expression_records (e ctx) : Records False (expression e ctx) :=
  Inference.Expressions.expression e ctx

@[effect_steps] theorem place_records (e) : Records False (place e) :=
  Inference.Expressions.place e

@[effect_steps] theorem hostCapture_records (e) : Records False (hostCapture e) :=
  Inference.Expressions.capture e

end ViveProofs.Effects.Generation
