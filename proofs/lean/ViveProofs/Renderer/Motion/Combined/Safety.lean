-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Combined.Called
import ViveProofs.Renderer.Profiles.Safety

/-! A prefix ending in an undefined operation would induce a prefix
    with the same failure on the ordinary worker. -/
namespace ViveProofs.Renderer.Motion
namespace Combined
open Vive.C.Scalar
open Vive.C.Scalar.Motion.Combined (Units unit)
variable {x y : Vive.C.TranslationUnit}

theorem failed (link : Units x.definitions y.definitions) (hot : Worker.resolve x.definitions sym = some h)
    (cold : Worker.resolve y.definitions sym = some c) (init : Inputs c vals)
    (bad : Hosted.Prefix x host (Program.start x.definitions sym (h.storage vals)) st .undefined final) :
    Hosted.Prefix y host (Program.start y.definitions sym (c.storage vals)) st .undefined final := by
  obtain ⟨mid,motion,peel⟩ := unit link
  let z := {y with definitions := mid}
  obtain ⟨m,found,⟨p⟩⟩ := Profiles.resolve peel cold
  have start := begin_ motion hot found (ready p init)
  let model := system (root := Scoped.frame h m) motion
  obtain ⟨_,steps,ends⟩ := Profiles.retreat (a := z) model bad (model.inspect start)
  cases ends
  rw [←Peeling.cells p] at steps
  obtain ⟨_,run_,_,last⟩ := Profiles.advance (a := z) (b := y) (Peeling.system peel) steps
    ⟨Peeling.allocated peel cold (Peeling.storage c vals),Peeling.initial peel _ _⟩
  cases last
  exact run_

end Combined

end ViveProofs.Renderer.Motion
