-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Target.Unit

/-! Specializing the unit under a speed setting selects exactly
    the directives identified by the actual macro environment. -/
namespace ViveProofs.Renderer.Target
open Vive.C.Scalar.Preprocessor Vive.C.Preprocessor

private theorem chosen (macros : Macros) : active macros = specialize (speed macros) := by
  unfold active
  rw [Projection.selected]
  unfold speed
  cases macros Speed.optimized <;> cases macros Speed.size <;> rfl

theorem actual (cfg : Settings) (defs : Defines) :
    active (fun name => (defs.lookup name).isSome) = Projection.source cfg defs := by
  rw [chosen,Projection.selected]
  rfl

theorem active_unit (flags : speed macros = fast) (checked : specialize fast original = some u) :
    active macros original = some u := by
  rw [chosen,flags]
  exact checked

end ViveProofs.Renderer.Target
