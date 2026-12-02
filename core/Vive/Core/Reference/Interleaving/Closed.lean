-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Balance

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open Ownership (Asset Balance)
open FrameOccupancy

/-- A closed scheduler never supplies a foreign result. -/
def closed : Driver Unit := fun _ _ _ _ => .error "no Reference provider"

theorem ordinaryVisit (step : Scheduler.step p cfg policy tick w t = .ok (next,v)) :
    Hosted.step driver p cfg policy tick (w,host) t = .ok (next,v,host) := by
  induction t generalizing tick next v with
  | active a =>
    change Scheduler.active p cfg policy a w = _ at step
    change select driver p cfg policy (fun _ => true) a (w,host) = _
    simp only [select,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false,advance,observe]
    split <;> simp_all [Except.map]
  | returned => cases step; rfl
  | joining a site cut l r il ir =>
    rw [Scheduler.step,Scheduler.visit.eq_def] at step
    rw [Hosted.step,Scheduler.visit.eq_def]
    dsimp only at step ⊢
    split at step
    · cases step; rfl
    · cases step; rfl
    · obtain ⟨_,joined,done⟩ := Result.bind_ok step
      cases done
      simp [joined,bind,Except.bind,pure,Except.pure]
    · split at step
      all_goals try split at step
      all_goals
        obtain ⟨⟨_,_⟩,call,done⟩ := Result.bind_ok step
        cases done
        first | have next := il call | have next := ir call
        unfold Hosted.step at next
        simp_all [bind,Except.bind,pure,Except.pure]

theorem ordinarySchedule (ran : Schedule.run p cfg policy task w ticks = .ok (after,v)) :
    run driver p cfg policy task (w,host) ticks = .ok (after,v,host) := by
  induction ticks generalizing task w with
  | nil => cases ran; rfl
  | cons tick ticks ih =>
    obtain ⟨⟨_,_⟩,one,rest⟩ := Result.bind_ok ran
    rw [run,ordinaryVisit one]
    exact ih rest

private theorem absent : Respondent p names closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h

private theorem unused : Accounted closed p (fun _ _ => 0) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ h => by cases h.reply⟩

/-- An actual closed run needs no assumptions about providers. -/
theorem stock {c : Certificate source p name} {w : World} (typed : Composition.Inputs p.records c.proc.decl args)
    (funds : Asset.capacity.frame args ≤ w.memory.held)
    (ran : Schedule.run p cfg policy (Execution.start c.proc args banks) w ticks = .ok (t,v)) :
    Forest source p c.frame.names policy c.proc args t ∧
      Balance (fun a => a.frame args) w.memory (held t) v.memory := by
  have hosted := ordinarySchedule (driver := closed) (host := ()) ran
  exact ⟨(prefixes typed absent hosted).1,balanced typed absent unused funds hosted⟩

theorem execute {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Scheduler.execute p c.proc args (Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) :
    ∃ tag slots, out.stop = .returned tag slots ∧ Composition.Outputs p.records c.proc.decl args tag slots ∧
      Balance (fun a => a.frame args) m (fun a => a.frame slots) out.memory := by
  have observed := Schedule.executed ran
  let g := Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model
  let boot := Scheduler.privateBanks {protocols := g.shared,memory := m} (System.initial args.size).toArray c.proc.decl.locals.length
  change ∃ ticks last w, Schedule.run p cfg policy (Execution.start c.proc args boot.1) boot.2 ticks =
    .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory at observed
  obtain ⟨_,_,_,done,equal⟩ := observed
  obtain ⟨live,kept⟩ := stock (w := boot.2) typed funds done
  obtain ⟨ok,slots,ret,final⟩ := live.returned
  rw [ret,equal] at kept
  exact ⟨ok,slots,ret,final,kept⟩

end Vive.Core.Reference.Interleaving.Hosted
