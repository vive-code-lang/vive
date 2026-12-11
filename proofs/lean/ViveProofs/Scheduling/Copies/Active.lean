-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.ActiveStep
import ViveProofs.Scheduling.Copies.Frame
import ViveProofs.Scheduling.Copies.Sites

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

open Scheduler (Activation)
namespace Projection
variable (b : Projection copies original) {a : Activation}

private theorem launch (loc : a.frame.proc ∈ copies.procs)
    (move : Interleaving.LaunchStep copies policy a w n out) :
    Interleaving.LaunchStep original policy (b.leaf a) w n (b.pair out) := by
  have same : Interleaving.launches policy (b.leaf a) = Interleaving.launches policy a := by
    simp only [Interleaving.launches,leaf,frame,b.header]
  cases move with
  | denied off => exact .denied (same.trans off)
  | @started gate l r lh rh allow valid first second assigned =>
    have grants : Scheduler.partition
        (Capabilities.forkCut (b.proc a.frame.proc) (restore b.name gate) (b.proc l).decl (b.proc r).decl)
        a.held = .ok (lh,rh) := by
      simpa only [Capabilities.forkCut,restore,b.header] using assigned
    have launch := Interleaving.LaunchStep.started (a := b.leaf a) (w := w) (no := n)
      (same.trans allow) (b.forks _ loc valid) (b.resolves first) (b.resolves second) grants
    simpa only [pair,task,leaf,frame,restore,Machine.frame,b.slots,b.header,Capabilities.forkCut] using launch

private theorem redirect_special (name : String → String) (ins : Instr) :
    Interleaving.Hosted.special (redirect name ins) = Interleaving.Hosted.special ins := by
  cases ins <;> try rfl
  case step op _ _ => cases op <;> rfl

theorem active (loc : a.frame.proc ∈ copies.procs)
    (run : Scheduler.active copies cfg policy a w = .ok out) :
    Scheduler.active original cfg policy (b.leaf a) w = .ok (b.pair out) := by
  have same := b.fetched (pc := a.frame.pc) loc
  change (b.leaf a).frame.proc.code[(b.leaf a).frame.pc]! = _ at same
  apply Interleaving.ActiveStep.runs
  cases Interleaving.active_step run with
  | bank site op =>
    rw [site] at same
    exact .bank same (by rw [b.bank,op]; rfl)
  | protocol site op =>
    rw [site] at same
    exact .protocol same (by rw [b.protocol,op]; rfl)
  | choice site =>
    rw [site] at same
    exact .choice same
  | fork site step =>
    rw [site] at same
    exact .fork same (b.launch loc step)
  | frame step plain =>
    exact .frame (b.advanceFrame loc step) (by rw [same,redirect_special,plain])

end Projection
end ViveProofs.Scheduling.Copies
