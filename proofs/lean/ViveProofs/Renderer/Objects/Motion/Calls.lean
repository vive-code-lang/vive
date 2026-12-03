-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Values

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Vars Slots)
open Vive.C.Scalar (Place Expr)
open Vive.C.Scalar.Motion (sources Memo Need)
open Renderer.Motion (cell)
open Words (number)

open Vive.C.Objects.Group (routes)
variable {s t : Slots}

theorem lends (before : Ready vs s cache n) (keep : Lends vs site n k) (made : routes vs formals site = some rs) :
    Ready vs (Vive.C.Objects.Group.restore s t rs) cache k :=
  updated before keep (fun _ h => Vive.C.Objects.Group.separate made h) (fun _ h => h.elim)

end ViveProofs.Renderer.Objects.Motion
