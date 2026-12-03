-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Simulation
import ViveProofs.Renderer.Profiles.Driver

/-! A common proof interface to the two deterministic C interpreters.
    A closed invocation has no external service. The open interpreter
    supplies a response and the corresponding host state. -/
namespace ViveProofs.Renderer.Peeling.Driver
open Vive.C.Scalar
open Foreign (Service BlockEffect)

export Profiles.Driver (Handler Config enact run zero done stuck next append remains)
variable (service : Handler σ)

theorem initial (s : Config σ) (checked : Typed s.1) : Typed (run service xs n s).1 := by
  cases service with
  | none => exact Peeling.run checked
  | some _ => exact replay checked

abbrev Together (h c : Config σ) := Related h.1 c.1 ∧ h.2 = c.2

theorem takes (m : Macro ys x y) (t : σ) :
    Together (enact service x t) (enact service y t) ∨ Together (enact service x t) (run service ys 1 (enact service y t)) :=
  Profiles.Driver.takes service Related.undefined m t

end ViveProofs.Renderer.Peeling.Driver
