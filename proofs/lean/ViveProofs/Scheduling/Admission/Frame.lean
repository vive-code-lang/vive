-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Machine

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation Task World)

namespace Mask
variable {a : Activation}

private theorem callCut (ds : Mask) (q : CheckedProc) (pc : Nat) (decl : Proc) :
    Capabilities.callCut (ds.proc q) pc decl = Capabilities.callCut q pc decl := by
  simp [Capabilities.callCut]

set_option maxHeartbeats 1500000 in
theorem advanceFrame (ds : Mask) (hit : ds.unchanged a.frame) :
    Scheduler.advanceFrame (ds.graph p) cfg policy (ds.leaf a) w =
      (Scheduler.advanceFrame p cfg policy a w).map ds.pair := by
  simp only [Scheduler.advanceFrame,leaf,frame_proc,frame_pc,frame_slots,declaration,fetched hit,machine ds hit,stack_length]
  cases Machine.advance p policy a.frame a.stack w.memory with
  | error reason =>
    dsimp only [Except.map,bind,Except.bind]
    split <;> first | rfl | (split <;> rfl)
  | ok out =>
    cases out with
    | stop =>
      dsimp only [Except.map,next,bind,Except.bind]
      split <;> first | rfl | (split <;> rfl)
    | next frame_ ks mem =>
      simp only [Except.map,next,bind,Except.bind,frame_slots,frame_proc,declaration,stack_length,callCut]
      generalize a.frame.proc.code[a.frame.pc]! = ins
      cases ins <;> try rfl
      case ret =>
        cases a.saved with
        | nil => rfl
        | cons prior stack =>
          cases hold : Scheduler.rejoin prior.cut a.held prior.held <;> simp [pure,Except.pure,hold] <;> rfl
      case step op y n =>
        cases op <;> try rfl
        all_goals simp only [Scheduler.allocation?,pure,Except.pure]
        all_goals repeat' first | rfl | split

end Mask

end ViveProofs.Scheduling.Admission
