-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Trips.Seek

/-! Every arm of the supplied helper computes the same word count
    and pointer write as the arithmetic model. A positive stride
    ensures that the divisions in the suffix are defined. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.C.Views.Runtime (Bindings)
variable {ctx : Bindings} {start limit first : UInt64} {p : CountParams}

theorem arm (f : Frame ctx start limit first p 0) (nz : p.step ≠ 0) :
    Runtime.Body.result "count" ctx (Expected.arm p.relation) =
      some (complete start first p (candidate first limit p)) := by
  unfold candidate
  cases p.relation <;> first | exact compare_ f nz _ _ | exact equal_ f nz | exact different f nz

theorem evaluated (checked : Checked header) (nz : p.step ≠ 0) :
    checked.run start limit p = some (Vive.C.Scalar.Ordered.Trips.result start limit p) := by
  unfold Checked.run
  rw [Runtime.Library.call,checked.accepted.1,Runtime.displacement,Runtime.shifted,checked.all]
  unfold Vive.C.Scalar.Ordered.Trips.result
  cases Runtime.shift? start p.negativePhase p.phase
  · rfl
  · exact arm (Runtime.frameAt ..) nz

end ViveProofs.Renderer.Ordered.Trips
