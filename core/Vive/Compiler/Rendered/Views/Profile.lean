-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views
import Vive.C.Preprocessor.Projection

/-! A view certificate can consume the complete export or the
    definition texts selected for a specific optimization profile.
    The selection applies after the real exporter has returned. -/
namespace Vive.Compiler.Rendered.Views.Profile
open Core
open C.Preprocessor (Settings Defines)

def pick (fast : Bool) (product : C.Export) :=
  (C.Preprocessor.Projection.specialize fast product.unit).map fun unit => {product with unit}

def active (cfg : Settings) (defs : Defines) (product : C.Export) :=
  (C.Preprocessor.Projection.source cfg defs product.unit).map fun unit => {product with unit}

theorem linked (cfg : Settings) (defs : Defines) : active cfg defs = pick (C.Preprocessor.Speed.enabled defs) := by
  funext product
  rw [active,C.Preprocessor.Projection.selected]
  rfl

def output (profile : Option Bool) (action : Result C.Export) : Result C.Export :=
  match profile with
  | none => action
  | some fast => do
    let raw ← action
    let some selected := pick fast raw | throw "unrecognized conditional C body"
    return selected

theorem origin (made : output (some fast) action = .ok item) : ∃ raw, action = .ok raw ∧ pick fast raw = some item := by
  obtain ⟨p,h,m⟩ := Result.bind_ok made
  cases hit : pick fast p <;> simp [hit,pure,Except.pure] at m
  exact ⟨p,h,m ▸ hit⟩
end Vive.Compiler.Rendered.Views.Profile
