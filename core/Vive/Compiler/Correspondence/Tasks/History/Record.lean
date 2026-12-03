-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Visit
import Vive.Compiler.Correspondence.Scheduling.Recording

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Task World)
open Scheduling (Runner stock driven)
open Interleaving.Schedule (run)
open Interleaving

/-- A concrete run paired with the address and both ends of each
    selected visit. The world projection retains the Reference
    state when the driver carries additional host state. -/
inductive Recorded (next : Runner σ) (world : σ → World) :
    Task → σ → List Nat → List Stamp → Task → σ → Prop where
  | nil : Recorded next world t w [] [] t w
  | cons (first : Scheduler.visit (next tick) tick w t = .ok (u,v))
      (tail : Recorded next world u v ticks steps done z) :
      Recorded next world t w (tick :: ticks) (stamp [] tick t u (world w) (world v) :: steps) done z

theorem Recorded.unique (r : Recorded next world t w ticks log a x)
    (s : Recorded next world t w ticks other b y) : log = other ∧ a = b ∧ x = y := by
  induction r generalizing other b y with
  | nil => cases s; exact ⟨rfl,rfl,rfl⟩
  | cons first _ ih =>
    cases s with
    | cons h tail =>
      cases first.symm.trans h
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

theorem Recorded.portion (r : Recorded next world t w ticks log a x)
    (permits : ∀ tick, Permits p (next tick) world) : Portion p [] t log a := by
  induction r with
  | nil => exact .nil
  | cons step _ ih => exact .cons ((permits _).visit step) ih

theorem stock_log (ran : run p cfg policy t w ticks = .ok (done,v)) :
    ∃ log, Recorded (stock p cfg policy) id t w ticks log done v := by
  induction ticks generalizing w t with
  | nil => cases ran; exact ⟨[],.nil⟩
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,step,rest⟩ := Result.bind_ok ran
    obtain ⟨_,more⟩ := ih rest
    exact ⟨_,.cons step more⟩

theorem hosted_log (ran : Hosted.run driver p cfg policy t w ticks admission = .ok (done,v)) :
    ∃ log, Recorded (driven driver p cfg policy admission) Prod.fst t w ticks log done v := by
  induction ticks generalizing w t with
  | nil => cases ran; exact ⟨[],.nil⟩
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,step,rest⟩ := Result.bind_ok ran
    obtain ⟨_,more⟩ := ih rest
    exact ⟨_,.cons step more⟩

theorem Recorded.stock (ran : Recorded (stock p cfg policy) id t w ticks log done v) : Portion p [] t log done :=
  ran.portion (fun _ _ _ _ _ visit => .ran visit)

theorem Recorded.hosted (ran : Recorded (driven driver p cfg policy admission) Prod.fst t w ticks log done v) :
    Portion p [] t log done := ran.portion (fun _ => History.hosted)

end Vive.Compiler.Correspondence.Tasks.History
