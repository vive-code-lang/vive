-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Reference.Provider.Scheduled

namespace Vive.Core.Reference.Scheduler

/-- Observers of the active frame, stack and memory can ignore bank
    bookkeeping. Either an allocation is denied or the value machine advances. -/
inductive FrameStep (p : Checked) (policy : RunPolicy) (a : Activation) (m : Memory) : Task → Memory → Prop where
  | denied (get : allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! = some (i,n,issue)) :
      FrameStep p policy a m (.active {a with frame := {a.frame with pc := n}}) m
  | stop (ran : Machine.advance p policy a.frame a.stack m = .ok (.stop result next)) :
      FrameStep p policy a m (.returned result a.held a.banks) next
  | next (ran : Machine.advance p policy a.frame a.stack m = .ok (.next b.frame b.stack next)) :
      FrameStep p policy a m (.active b) next

theorem allocation_refusal (get : allocation? decl ins = some (i,n,issue)) :
    ∃ op y, ins = .step op y n ∧ Provider.canRefuse op := by
  unfold allocation? at get
  split at get <;> try contradiction
  all_goals try split at get
  all_goals cases get <;> exact ⟨_,_,rfl,rfl⟩

theorem frame_step (ran : advanceFrame p cfg policy a w = .ok (t,v)) : FrameStep p policy a w.memory t v.memory := by
  unfold advanceFrame at ran
  dsimp only at ran
  cases get : allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [get] at ran
  case' some pair =>
    obtain ⟨i,n,issue⟩ := pair
    split at ran
    · cases ran; exact .denied get
  all_goals
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨next,step,done⟩ := Result.bind_ok ran
    cases next with
    | stop => cases done; exact .stop step
    | next f stack m =>
      simp only [bind,Except.bind,pure,Except.pure] at done
      repeat' first | cases done; exact .next step | split at done <;> try contradiction

end Vive.Core.Reference.Scheduler
