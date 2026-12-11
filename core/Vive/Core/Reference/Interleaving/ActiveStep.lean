-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running

/-! Observe a scheduler turn before projecting it to a worker history,
    a call tree or a property of the live frames. -/
namespace Vive.Core.Reference.Interleaving
open Scheduler (Task World Activation)
open Vive.Runtime.Service (RunOptions)

/-- A refused launch preserves the world. A launch resolves both
    workers, partitions the caller's grants and allocates the left
    worker's banks before the right worker's. -/
inductive LaunchStep (p : Checked) (policy : RunPolicy) (a : Activation) (w : World)
    (no : Nat) : Task × World → Prop where
  | denied (off : launches policy a = false) :
      LaunchStep p policy a w no (.active {a with frame := {a.frame with pc := no}},w)
  | started (on : launches policy a = true)
      (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (left : Machine.findProc p fork.left.name = .ok l)
      (right : Machine.findProc p fork.right.name = .ok r)
      (grants : Scheduler.partition (Capabilities.forkCut a.frame.proc fork l.decl r.decl) a.held = .ok (lh,rh)) :
      LaunchStep p policy a w no
        (let (lb,first) := Scheduler.privateBanks w (gatherArgs a.banks fork.left.slots) l.decl.locals.length
         let (rb,last) := Scheduler.privateBanks first (gatherArgs a.banks fork.right.slots) r.decl.locals.length
         (.joining (suspend a fork) fork (Capabilities.forkCut a.frame.proc fork l.decl r.decl)
           (.active {frame := Machine.frame l (gather a.frame.slots fork.left),held := lh,banks := lb})
           (.active {frame := Machine.frame r (gather a.frame.slots fork.right),held := rh,banks := rb}),last))

theorem launch_step (pc : a.frame.proc.code[a.frame.pc]! = .step .joinStart yes no)
    (ran : Scheduler.active p cfg policy a w = .ok out) : LaunchStep p policy a w no out := by
  simp only [Scheduler.active,pc] at ran
  split at ran
  · rename_i blocked
    cases ran
    exact .denied (by simpa [launches,←Bool.not_or] using blocked)
  · rename_i allowed
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨_,site,ran⟩ := Result.bind_ok ran
    obtain ⟨_,left,ran⟩ := Result.bind_ok ran
    obtain ⟨_,right,ran⟩ := Result.bind_ok ran
    obtain ⟨_,lp,putL⟩ := Result.bind_ok left
    obtain ⟨_,rp,putR⟩ := Result.bind_ok right
    cases putL; cases putR
    obtain ⟨⟨_,_⟩,grants,done⟩ := Result.bind_ok ran
    cases done
    have on : launches policy a = true := by
      cases admit : policy.admitParallel
      · simpa [launches,admit] using allowed
      · simp [launches,admit]
    exact .started on site lp rp grants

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
  | frame (ran : Scheduler.advanceFrame p cfg policy a w = .ok out) : ActiveStep p cfg policy a w out

theorem active_step (ran : Scheduler.active p cfg policy a w = .ok out) : ActiveStep p cfg policy a w out := by
  have initial := ran
  unfold Scheduler.active at ran
  dsimp only at ran
  generalize site : a.frame.proc.code[a.frame.pc]! = ins at ran
  cases ins <;> try exact .frame ran
  case step op _ _ =>
    cases op <;> try exact .frame ran
    case bank => exact .bank site ran
    case protocol => exact .protocol site ran
    case choice => cases ran; exact .choice site
    case joinStart => exact .fork site (launch_step site initial)

end Vive.Core.Reference.Interleaving
