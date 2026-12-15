-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Called
import ViveProofs.Renderer.Profiles.Safety

/-! A prefix ending in an undefined operation would induce a prefix
    with the same failure on the ordinary worker. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar
open Vive.C.Scalar.Motion (Units)
variable {x y : Vive.C.TranslationUnit}

theorem failed (link : Units x.definitions y.definitions) (hot : Worker.resolve x.definitions sym = some h)
    (cold : Worker.resolve y.definitions sym = some c) (init : Inputs c vals)
    (bad : Hosted.Prefix x host (Program.start x.definitions sym (h.storage vals)) st .undefined final) :
    Hosted.Prefix y host (Program.start y.definitions sym (c.storage vals)) st .undefined final := by
  let model := system (root := Scoped.frame h c) link
  have start := begin_ link hot cold init
  obtain ⟨_,steps,ends⟩ := Profiles.retreat (a := y) model bad (model.inspect start)
  cases ends
  exact steps

end ViveProofs.Renderer.Motion
