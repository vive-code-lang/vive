-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Unsaved.Analysis

namespace Vive.Core.Reference.BankLifetime
namespace Unsaved

open System (Row)
open Scheduler (Task Activation World boot)
open Interleaving (hit)
open Interleaving.Hosted (run Driver)
variable {q : CheckedProc} {a : Activation} {t : Task} {driver : Driver σ} {args : Slots}

/-- The bank metadata is read from the physical array reconstructed
    at this site. A restored word needs a nonempty saved-word stack. -/
theorem restore (init : Initial a.banks)
    (ran : Scheduler.runBank cfg a w (.restore i k) y n = .ok (t,z)) :
    t = .active (continued a n a.frame.slots (Scheduler.physical a.frame.slots a.banks).toArray) := by
  simp only [Scheduler.runBank,IR.BankOp.model,System.exec] at ran
  cases entry : (Scheduler.physical a.frame.slots a.banks)[k]? <;> simp only [entry,bind,Option.bind] at ran
  · contradiction
  rename_i row
  have empty := (init.physical a.frame.slots k row (by simpa using entry)).2
  simp only [Row.restore?,empty,Option.pure_def,Bool.false_eq_true,↓reduceIte] at ran
  cases ran
  rfl

private theorem next (s : State q (.active a)) (plan : BeforeSave q)
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : State q t := by
  cases s with
  | active proc stack here banks =>
    subst q
    have pc : a.frame.pc < a.frame.proc.code.size := of_decide_eq_true (Bool.and_eq_true_iff.mp here).1
    have site := getElem?_pos a.frame.proc.code a.frame.pc pc
    generalize a.frame.proc.code[a.frame.pc] = ins at site
    have ok := plan.at here site
    cases ins with
    | ret tag =>
      simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,stack,pure_bind] at ran
      cases ran; exact .done banks
    | fault =>
      simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
      cases ran; exact .fault
    | jump y =>
      simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
      cases ran; exact .active rfl stack ok banks
    | step op y n =>
      simp only [permits] at ok
      unfold permitted at ok
      split at ok
      · simp only [Scheduler.active,hit site] at ran
        rw [restore banks ran]
        exact .active rfl stack ok (banks.physical _)
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨simple,yes⟩,no⟩ := ok
      have permit (tag : Bool) : Unsaved.here a.frame.proc (if tag then y else n) := by
        cases tag <;> assumption
      unfold Unsaved.simple at simple
      split at simple
      · rename_i i _
        cases got : liveAt a.frame.slots i <;>
          simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure] at ran
        split at ran <;> cases ran
        · exact .active rfl stack yes (banks.closed i)
        · exact .active rfl stack yes banks
      · simp [Scheduler.active,hit site,pure,Except.pure] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact .active rfl stack (permit _) banks
      · rw [step_ordinary simple site] at ran
        cases result : runOp policy a.frame.slots w.memory op <;> simp [result,Except.map] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact .active rfl stack (permit _) banks

private theorem State.step (s : State q t) (plan : BeforeSave q)
    (ran : Interleaving.Hosted.step driver p cfg policy tick (w,host) t admit = .ok (u,z,after)) : State q u := by
  cases t with
  | joining => cases s
  | returned => cases ran; exact s
  | active a =>
    obtain ⟨_,move⟩ := Linked.activity_of_select (a := a) ran
    cases move with
    | ordinary raw => exact next s plan raw
    | waiting => exact s
    | returned site _ _ _ _ =>
      cases s with
      | active proc _ here _ =>
        subst q
        have denied := plan.at here site
        contradiction

theorem State.schedule (s : State q t) (plan : BeforeSave q)
    (ran : run driver p cfg policy t (w,host) ticks admit = .ok (u,z,after)) : State q u := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact s
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,step,done⟩ := Result.bind_ok ran
    exact ih (s.step plan step) done

theorem BeforeSave.prefix (plan : BeforeSave q)
    (ran : run driver p cfg policy (boot q args grants mem 17).1
      ((boot q args grants mem 17).2,host) ticks admit = .ok (t,w,after)) : State q t :=
  (State.active rfl rfl plan.1 Initial.boot).schedule plan ran

theorem State.through (live : Linked.Tracked p args t w) (s : State q t) (plan : BeforeSave q)
    (ok : Linked.Compatible p driver) (first : (positions t).Holds key realm token xs)
    (before : run driver p cfg policy t (w,host) ticks admit = .ok (mid,m,middle))
    (later : run driver p cfg policy mid (m,middle) tail admit = .ok (u,z,after))
    (last : (positions u).Holds key realm other ys) :
    Linked.Continuous (positions mid) key realm token other xs ys := by
  have end_ := (s.schedule plan before).schedule plan later
  obtain ⟨now,part⟩ := live.hosted ok before
  exact Table.Flow.continuous live.named part (now.hosted ok later).2 first last (.inr end_.raw)

end Unsaved

end Vive.Core.Reference.BankLifetime
