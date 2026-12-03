-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Closed
import Vive.Core.Reference.Interleaving.Runnable.Active

/-! Local obligations imply progress for every requested finite schedule.
    A waiting provider may return no reply and retain its activation. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Activation Task World)

def Available (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (driver : Hosted.Driver σ) (task : Task) (w : World) (host : σ) :=
  Grants p cfg task w ∧ ∀ path a, Hosted.focus path task = some a →
    ∃ instr, a.frame.proc.code[a.frame.pc]? = some instr ∧ Data p cfg policy a w driver host instr

private theorem Available.supports (ready : Available p cfg policy driver t w host) :
    Supports (fun a => (Hosted.select driver p cfg policy allow a (w,host)).isOk) t := by
  obtain ⟨auth,here⟩ := ready
  induction t with
  | returned => trivial
  | active a =>
    obtain ⟨instr,site,has⟩ := here [] a rfl
    exact select auth site has
  | joining _ _ _ _ _ il ir =>
    exact ⟨il auth.1 (fun path => here (false::path)),ir auth.2.1 (fun path => here (true::path)),auth.2.2⟩

theorem Available.step (ready : Available p cfg policy driver t w host) :
    (Hosted.step driver p cfg policy tick (w,host) t allow).isOk :=
  visit ready.supports

/-- Reachability here includes the original state at the empty schedule. -/
def Throughout (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (driver : Hosted.Driver σ) (initial : Task) (w : World) (host : σ)
    (admit : Nat → Activation → Bool) :=
  ∀ ticks t v after, Hosted.run driver p cfg policy initial (w,host) ticks admit = .ok (t,v,after) →
    Available p cfg policy driver t v after

theorem Throughout.run (ready : Throughout p cfg policy driver initial w host admit) (ticks : List Nat) :
    ∃ t v after, Hosted.run driver p cfg policy initial (w,host) ticks admit = .ok (t,v,after) := by
  induction ticks generalizing initial w host with
  | nil => exact ⟨_,_,_,rfl⟩
  | cons tick tail ih =>
    have initial := ready [] _ _ _ rfl
    obtain ⟨⟨t,v,next⟩,step⟩ := result (initial.step (tick := tick) (allow := admit tick))
    rw [Hosted.run,step]
    apply ih
    intro ticks task world host ran
    exact ready (tick::ticks) task world host (by rw [Hosted.run,step]; exact ran)

private theorem closedActive {a : Activation}
    (ran : Hosted.select Hosted.closed p cfg policy (fun _ => true) a (w,()) = .ok (t,v,())) :
    Scheduler.active p cfg policy a w = .ok (t,v) := by
  simp only [Hosted.select,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,Hosted.advance] at ran
  cases done : Hosted.observe Hosted.closed p cfg policy a w () with
  | error => rw [done] at ran; contradiction
  | ok pair =>
    simp only [done,Except.map,Except.ok.injEq] at ran
    have activity := pair.property
    rw [ran] at activity
    cases activity with
    | ordinary ran => exact ran
    | waiting | returned => contradiction

private theorem stockStep (ran : Hosted.step Hosted.closed p cfg policy tick (w,()) t = .ok (u,v,())) :
    Scheduler.step p cfg policy tick w t = .ok (u,v) := by
  induction t generalizing tick u v with
  | active a => exact closedActive ran
  | returned => cases ran; rfl
  | joining a site cut left right il ir =>
    rw [Hosted.step,Scheduler.visit.eq_def] at ran
    rw [Scheduler.step,Scheduler.visit.eq_def]
    dsimp only at ran ⊢
    split at ran
    · cases ran; rfl
    · cases ran; rfl
    · obtain ⟨_,join,done⟩ := Result.bind_ok ran
      cases done
      simp [join,bind,Except.bind,pure,Except.pure]
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨_,_,_⟩,call,done⟩ := Result.bind_ok ran
        cases done
        first | have next := il call | have next := ir call
        unfold Scheduler.step at next
        simp_all [bind,Except.bind,pure,Except.pure]

/-- One ordinary tick preserves readiness for every subsequent prefix. -/
theorem Throughout.next (ready : Throughout p cfg policy Hosted.closed t w () (fun _ _ => true)) (tick : Nat) :
    ∃ u v, Scheduler.step p cfg policy tick w t = .ok (u,v) ∧
      Throughout p cfg policy Hosted.closed u v () (fun _ _ => true) := by
  have here := ready [] _ _ _ rfl
  obtain ⟨⟨u,v,_⟩,one⟩ := result (here.step (tick := tick) (allow := fun _ => true))
  refine ⟨u,v,stockStep one,?_⟩
  intro ticks task world state ran
  exact ready (tick::ticks) task world state (by rw [Hosted.run,one]; exact ran)

/-- A closed host never provides a native reply, so each successful
    closed trace is exactly a trace of the ordinary scheduler. -/
theorem stockRun (ran : Hosted.run Hosted.closed p cfg policy t (w,()) ticks = .ok (u,v,())) :
    Schedule.run p cfg policy t w ticks = .ok (u,v) := by
  induction ticks generalizing t w with
  | nil => cases ran; rfl
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,one,rest⟩ := Result.bind_ok ran
    rw [Schedule.run,stockStep one]
    exact ih rest

theorem Throughout.stock (ready : Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (ticks : List Nat) : ∃ u v, Schedule.run p cfg policy t w ticks = .ok (u,v) := by
  obtain ⟨u,v,_,ran⟩ := ready.run ticks
  exact ⟨u,v,stockRun ran⟩

end Vive.Core.Reference.Interleaving.Runnable
