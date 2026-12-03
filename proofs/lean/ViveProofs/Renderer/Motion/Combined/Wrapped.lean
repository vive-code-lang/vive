-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Combined
import ViveProofs.Renderer.Motion.Wrapped
import ViveProofs.Renderer.Peeling.Wrapped

/-! The same wrapper can call either kind of transformed worker.
    The intermediate unit preserves the wrapper-visible result. -/
namespace ViveProofs.Renderer.Motion
namespace Combined
open Vive.C.Scalar
open Vive.C.Scalar.Motion.Combined (Units Choice unit worker)
open Profiles (FitsWrapper)

theorem fits (link : Units hs cs) (selected : Choice h c (Vive.C.Scalar.Motion.providers hs)) (carry : Carried a args) : FitsWrapper hs cs h c a args := by
  obtain ⟨mid,u,v⟩ := unit link
  obtain ⟨_,⟨m⟩,⟨p⟩⟩ := worker selected
  have one := Motion.fits u m carry
  have two := Peeling.fits (a := a) (args := args) v p
  refine ⟨one.called.trans two.called,?_⟩
  intro calls _ driver start stop dest caller ok out
  exact (one.body (two.called.mpr calls) driver start stop dest caller ok out).trans
    (two.body calls driver start stop dest caller ok out)

end Combined

end ViveProofs.Renderer.Motion
