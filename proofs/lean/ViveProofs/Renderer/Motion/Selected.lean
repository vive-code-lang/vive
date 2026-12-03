-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Motion
import ViveProofs.Renderer.Profiles.Selection
import ViveProofs.Renderer.Motion.Combined.Called

/-! Select the active C macro branch and its actual worker storage.
    The physical execution projects onto the ordinary unit used
    by the Core-to-C certificate. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar
open Vive.C.Scalar.Scoped (frame)
open Vive.C.Scalar.Preprocessor (Macros)
open Vive.Compiler.Rendered.Motion (Selected)
open Profiles (choice WorkerAt)
variable {w h : Worker}

theorem call_iff (c : Selected action proof) (flags : Macros)
    (current : WorkerAt c flags sym h) (ordinary : Worker.resolve c.unit.definitions sym = some w)
    (inputs : Inputs w args) :
    (∃ n, Program.invoke c.unit.definitions sym n (w.storage args) = .returned ok dest) ↔
      ∃ store, (frame h w).cut store = dest ∧
        ∃ n, Target.call flags c.original sym n (h.storage args) = .returned ok store := by
  simp only [Target.call,Profiles.active]
  have eq := Combined.called_iff (ok := ok) (dest := dest) (Profiles.units c flags) current ordinary inputs
  simpa only [Control.invoke,Control.returned] using eq

theorem exec_iff (c : Selected action proof) (flags : Macros)
    (current : WorkerAt c flags sym h) (ordinary : Worker.resolve c.unit.definitions sym = some w)
    (inputs : Inputs w args) :
    Hosted.Linked c.unit sym (w.storage args) service st ok dest final ↔
      ∃ store, (frame h w).cut store = dest ∧
        Target.exec flags c.original sym (h.storage args) service st ok store final := by
  simp only [Target.exec,Profiles.active,Option.some.injEq,exists_eq_left',← Control.linked_iff]
  exact Combined.linked_iff (Profiles.units c flags) current ordinary inputs

end ViveProofs.Renderer.Motion
