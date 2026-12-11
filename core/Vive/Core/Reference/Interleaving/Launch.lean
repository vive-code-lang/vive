-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution

/-! A scheduler fork connects the selected site, worker lookups,
    grant partition and bank transfer to the exact task and world. -/
namespace Vive.Core.Reference.Interleaving
open Scheduler (Task World Activation)

theorem hit {q : CheckedProc} {pc : Nat} {ins : Instr} (site : q.code[pc]? = some ins) : q.code[pc]! = ins := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site,Option.getD_some]

def gather (caller : Slots) (arm : Parallel.Arm) : Slots :=
  gatherArgs caller arm.slots

def suspend (a : Activation) (s : Parallel.Site) : Activation :=
  {a with frame := {a.frame with slots := moveArgs a.frame.slots (s.left.slots ++ s.right.slots)}}

def launches (policy : RunPolicy) (a : Activation) := policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork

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

/-- The recorded policy and worker evidence suffice to reproduce the
    complete successful scheduler result at a fork instruction. -/
theorem LaunchStep.runs (pc : a.frame.proc.code[a.frame.pc]! = .step .joinStart yes no)
    (step : LaunchStep p policy a w no out) : Scheduler.active p cfg policy a w = .ok out := by
  cases step with
  | denied off =>
    unfold launches at off
    simp only [Scheduler.active,pc,←Bool.not_or,off,Bool.not_false,↓reduceIte]
    rfl
  | started on site left right grants =>
    unfold launches at on
    simp only [Scheduler.active,pc,←Bool.not_or,on,Bool.not_true,Bool.false_eq_true,if_false,
      site,left,right,bind,Except.bind,pure,Except.pure,Machine.frame,grants]
    rfl

end Vive.Core.Reference.Interleaving
