-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Ordinary

/-! # Launch admission and collection

    A refused launch advances the original caller. A successful
    launch hands off the actual capture slots and parks the caller.
    Once both workers return, the selected continuation and both
    restored slot lists agree with the actor-map transition. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Execution)
open Reference (restoreArgs)

variable {contracts : Effects.Control.Contracts}
variable {p : Checked} {cert : Effects.Control.Certificate p name contracts} {a : Activation}

private theorem lookup (h : p.procedure key = .ok proc) : Reference.Machine.findProc p key = .ok proc := by
  unfold Checked.procedure at h
  unfold Reference.Machine.findProc
  cases get : p.findProc? key <;> simp only [get,Option.elim_none,Option.elim_some] at h
  · contradiction
  · exact h

theorem fork (model : Execution cert env s v) (map : Aligned who (.active a) v) (body : Body p a)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok f)
    (ran : Reference.Scheduler.active p cfg policy a w = .ok (next,z)) :
    Moves cert env who v v.resources next := by
  have at_ := (Reference.ParallelReturn.site_calls _ _ _ site).2.1
  obtain ⟨_,_,left,right,⟨_,go⟩,⟨_,no⟩⟩ := model.dispatch map.running body.present body.plain at_ site
  simp only [Reference.Scheduler.active,hit at_] at ran
  split at ran
  · cases ran
    exact ⟨_,_,no,rfl,map.edit _ Leaf.active rfl⟩
  · obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    simp only [site,lookup left,lookup right,bind,Except.bind,pure,Except.pure] at ran
    split at ran <;> try contradiction
    cases ran
    exact ⟨_,_,go,rfl,map.spawn site rfl _ _⟩

theorem worker (model : Execution cert env s v) (map : Aligned who (.active a) v) (body : Body p a)
    (ran : Reference.Scheduler.active p cfg policy a w = .ok (next,z)) :
    Moves cert env who v v.resources next := by
  obtain ⟨op,at_,kind⟩ := classified model map.running body
  cases kind with
  | regular plain => exact ordinary model map body at_ plain (Hosted.ordinary_action at_ plain ran)
  | fork site => exact fork model map body site ran
  | bank =>
    simp only [Reference.Scheduler.active,hit at_] at ran
    cases Hosted.bank_step ran with
    | advance effect =>
      obtain ⟨_,step⟩ := model.bank map.running body.present body.plain at_ effect
      exact ⟨_,_,step,rfl,map.edit _ Leaf.active rfl⟩

def joined (a : Live) (site : Parallel.Site) (l : Bool) (xs : Reference.Slots) (r : Bool) (ys : Reference.Slots) : Live :=
  ⟨{a.frame with pc := site.continuation l r,slots := restoreArgs (restoreArgs a.frame.slots site.left.slots xs) site.right.slots ys},a.stack⟩

theorem collect (model : Execution cert env s v)
    (map : Aligned who (.joining a site cut (.returned (.returned l xs) lh lb) (.returned (.returned r ys) rh rb)) v)
    (present : p.procedure a.frame.proc.decl.name = .ok a.frame.proc)
    (reply : joined (live a) site l xs r ys = live next) :
    Moves cert env who v v.resources (.active next) := by
  obtain ⟨before,parent,gate,held⟩ := map.parked
  obtain ⟨x,left,vx⟩ := (map.child true).done
  obtain ⟨y,right,vy⟩ := (map.child false).done
  have eq : before.frame.proc = a.frame.proc := congrArg (fun f : Live => f.frame.proc) held
  rw [←eq] at present
  obtain ⟨w,step⟩ := model.join parent left right present gate
  change Execution cert env w (Progress.resume v who (joined (park before site) site l x.frame.slots r y.frame.slots)) at step
  rw [vx,vy,held,reply] at step
  exact ⟨w,_,step,rfl,map.join next⟩

end ViveProofs.Concurrency.Blocking
