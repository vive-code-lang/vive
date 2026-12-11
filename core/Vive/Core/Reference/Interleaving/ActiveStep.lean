-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.Reference.Interleaving.Launch

/-! Observe a scheduler turn before projecting it to a worker history,
    a call tree or a property of the live frames. -/
namespace Vive.Core.Reference.Interleaving
open Scheduler (Task World Activation)
open Vive.Runtime.Service (RunOptions)

inductive ActiveStep (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (a : Activation)
    (w : World) : Task × World → Prop where
  | bank (site : a.frame.proc.code[a.frame.pc]! = .step (.bank op) y n)
      (ran : Scheduler.runBank cfg a w op y n = .ok out) : ActiveStep p cfg policy a w out
  | protocol (site : a.frame.proc.code[a.frame.pc]! = .step (.protocol op) y n)
      (ran : Scheduler.runProtocol cfg a w op.model y n = .ok out) : ActiveStep p cfg policy a w out
  | choice (site : a.frame.proc.code[a.frame.pc]! = .step .choice y n) :
      ActiveStep p cfg policy a w (.active {a with frame := {a.frame with pc := if cfg.branch then y else n}},w)
  | fork (site : a.frame.proc.code[a.frame.pc]! = .step .joinStart y n)
      (launch : LaunchStep p policy a w n out) : ActiveStep p cfg policy a w out
  | frame (ran : Scheduler.advanceFrame p cfg policy a w = .ok out)
      (plain : Hosted.special a.frame.proc.code[a.frame.pc]! = false) : ActiveStep p cfg policy a w out

theorem active_step (ran : Scheduler.active p cfg policy a w = .ok out) : ActiveStep p cfg policy a w out := by
  have initial := ran
  unfold Scheduler.active at ran
  dsimp only at ran
  generalize site : a.frame.proc.code[a.frame.pc]! = ins at ran
  cases ins <;> try exact .frame ran (by rw [site]; rfl)
  case step op _ _ =>
    cases op <;> try exact .frame ran (by rw [site]; rfl)
    case bank => exact .bank site ran
    case protocol => exact .protocol site ran
    case choice => cases ran; exact .choice site
    case joinStart => exact .fork site (launch_step site initial)

theorem active_plain (plain : Hosted.special a.frame.proc.code[a.frame.pc]! = false) :
    Scheduler.active p cfg policy a w = Scheduler.advanceFrame p cfg policy a w := by
  dsimp only [Scheduler.active]
  generalize a.frame.proc.code[a.frame.pc]! = ins at plain ⊢
  cases ins <;> try rfl
  case step op _ _ => cases op <;> first | rfl | contradiction

/-- The selected branch and its evidence reproduce the complete turn. -/
theorem ActiveStep.runs (step : ActiveStep p cfg policy a w out) :
    Scheduler.active p cfg policy a w = .ok out := by
  cases step with
  | bank site ran | protocol site ran => simpa only [Scheduler.active,site] using ran
  | choice site => simp only [Scheduler.active,site]; rfl
  | fork site ran => exact LaunchStep.runs site ran
  | frame ran plain => rw [active_plain plain]; exact ran

end Vive.Core.Reference.Interleaving
