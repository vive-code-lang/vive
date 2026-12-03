-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Profiles
import ViveProofs.Renderer.Target.Workers
import ViveProofs.Renderer.Profiles.Unit

/-! The profile chosen by the actual C preprocessing condition. Its
    definitions are related to the ordinary unit under either flag. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar Vive.C.Scalar.Preprocessor
open Vive.Compiler.Rendered.Profiles (Selected)
variable (c : Selected strategy action proof) (macros : Macros)

def choice := if speed macros then c.hot else c.unit

theorem active : Vive.C.Scalar.Preprocessor.active macros c.original = some (choice c macros) := by
  unfold choice
  cases flag : speed macros
  · exact Target.active_unit flag c.picked
  · exact Target.active_unit flag c.active

theorem units : Vive.C.Scalar.Profiles.Units (strategy (choice c macros).definitions) (choice c macros).definitions c.unit.definitions := by
  unfold choice
  cases speed macros
  · exact Vive.C.Scalar.Profiles.reflexive _ _
  · exact c.paired

abbrev WorkerAt (symbol : String) (w : Worker) := Worker.resolve (choice c macros).definitions symbol = some w

theorem found (ordinary : Worker.resolve c.unit.definitions symbol = some w) : ∃ h, WorkerAt c macros symbol h := by
  obtain ⟨h,read,_⟩ := resolve (units c macros) ordinary
  exact ⟨h,read⟩

end ViveProofs.Renderer.Profiles
