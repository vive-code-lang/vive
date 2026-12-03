-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Simulation
import ViveProofs.Renderer.Profiles.Costs
import ViveProofs.Renderer.Profiles.Execution

/-! Complete executions of the two workers from matching arguments.
    Physical storage on the motion side includes the additional
    automatic objects; observable storage is its public projection. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame)
variable {h c : Worker} {xs ys : List String}

theorem arguments (pair : Pair h c offer) (ok : Inputs c vals) : Inputs h vals := by
  simpa only [Inputs,Input,pair.extends_.1] using ok

theorem begin_ (units : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) :
    Coupled (providers xs) (frame h c) (Program.start ys sym (c.storage vals)) (Program.start xs sym (h.storage vals)) := by
  obtain ⟨p⟩ := Profiles.paired units hot cold
  refine ⟨initial p hot cold (arguments p init),?_⟩
  rw [Program.start,hot]
  exact Peeling.fresh h vals

theorem called_iff (units : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) :
    (∃ n, Program.invoke ys sym n (c.storage vals) = .returned ok dest) ↔
      ∃ store, (frame h c).cut store = dest ∧ ∃ n, Program.invoke xs sym n (h.storage vals) = .returned ok store := by
  have pair : Profiles.Driver.Together (Coupled (providers xs) (frame h c)) (Program.start ys sym (c.storage vals),())
      (Program.start xs sym (h.storage vals),()) := ⟨begin_ units hot cold init,rfl⟩
  simpa [Profiles.Driver.run,Program.invoke] using
    Profiles.Driver.returns_iff (flag := ok) (dest := dest) (t := ()) none (system units) pair

theorem no_undefined (units : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) (safe : ∀ n, Program.invoke ys sym n (c.storage vals) ≠ .undefined) :
    Program.invoke xs sym n (h.storage vals) ≠ .undefined := by
  have pair : Profiles.Driver.Together (Coupled (providers xs) (frame h c)) (Program.start ys sym (c.storage vals),())
      (Program.start xs sym (h.storage vals),()) := ⟨begin_ units hot cold init,rfl⟩
  exact (Profiles.Driver.defined none (system units) pair).mp safe n

theorem linked_iff (units : Units xs ys) (hot : Worker.resolve xs sym = some h) (cold : Worker.resolve ys sym = some c)
    (init : Inputs c vals) :
    Foreign.Execution ys host (Program.start ys sym (c.storage vals)) st ok dest final ↔
      ∃ store, (frame h c).cut store = dest ∧
        Foreign.Execution xs host (Program.start xs sym (h.storage vals)) st ok store final :=
  Profiles.executions (system units) (begin_ units hot cold init)

end ViveProofs.Renderer.Motion
