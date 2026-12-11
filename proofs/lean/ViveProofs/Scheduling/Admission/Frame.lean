-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Relabel.Frame
import ViveProofs.Scheduling.Admission.Machine

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation Task World)

namespace Mask
variable {a : Activation}

private theorem redirect_id (i : Instr) : Copies.redirect id i = i := by
  cases i <;> try rfl
  case step op _ _ => cases op <;> rfl

theorem advanceFrame (ds : Mask) (hit : ds.unchanged a.frame) :
    Scheduler.advanceFrame (ds.graph p) cfg policy (ds.leaf a) w =
      (Scheduler.advanceFrame p cfg policy a w).map ds.pair := by
  have site : (ds.proc a.frame.proc).code[a.frame.pc]! = Copies.redirect id a.frame.proc.code[a.frame.pc]! := by
    rw [redirect_id,fetched hit]
  exact ds.relabel.advanceFrame site (machine ds hit)

end Mask
end ViveProofs.Scheduling.Admission
