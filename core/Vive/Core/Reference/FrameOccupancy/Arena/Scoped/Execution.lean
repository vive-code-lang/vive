-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Serial
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Action
import Vive.Core.Reference.Interleaving.Lifetime
import Vive.Core.Reference.Scheduler

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Machine Interleaving
open FrameOccupancy.Composition (Inputs Outputs)
open Scheduler (World Task)

variable {c : Arena.Certificate src p entry}

structure Scheduled (c : Arena.Certificate src p entry) (policy : RunPolicy) (args : Slots)
    (outside : Counts) (tags : Tags) (task : Task) (m : Memory) : Prop where
  forest : Forest c policy c.root args task
  rights : Reserved p c.root task outside tags m
  store : Valid p.records tags m

theorem Scheduled.access (s : Scheduled c policy args outside tags task m) (law : Certificate c) :
    Needs tags m task := law.needs s.forest s.rights.ledger s.rights.tree

theorem Scheduled.returned (s : Scheduled c policy args outside tags (.returned stop held banks) m) :
    Returned p c.root args outside tags stop m := by
  obtain ⟨forest,rights,store⟩ := s
  cases forest with | done _ ret _ => exact ⟨store,_,_,rfl,ret.2,rights.ledger⟩

theorem Certificate.start (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (store : Valid p.records tags m) :
    Scheduled c policy args outside tags (Execution.start c.root args banks) m := by
  have first : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  have live : Forest c policy c.root args (Execution.start c.root args banks) :=
    .active ⟨first,first.enter,⟨_,.root,.entry⟩⟩
  exact ⟨live,⟨by simpa [holdings,Execution.start,worker,pile,Machine.frame,law.entered typed] using initial.1,initial.2⟩,store⟩

theorem Scheduled.step (s : Scheduled c policy args outside tags task w.memory) (law : Certificate c)
    (event : Hosted.Event driver p cfg policy task w host last v after) (accounted : Hosted.Accounted driver p bond)
    (funds : Hosted.total bond task host .capacity + pending .capacity w.memory ≤ w.memory.held) :
    ∃ later, Extends w.memory tags v.memory later ∧ Scheduled c policy args outside later last v.memory ∧
      Arena.Balance (Hosted.total bond task host) w.memory (Hosted.total bond last after) v.memory := by
  obtain ⟨tree,_,next,grow,ledger⟩ := law.event event s.forest s.rights s.store
  obtain ⟨forest,stored,held⟩ := Arena.event event law.control accounted s.forest
    (grow.needs s.store (s.access law)) (grow.valid s.store) (by omega)
  exact ⟨next,grow,⟨forest,⟨ledger,tree⟩,stored⟩,held⟩

theorem Scheduled.path (s : Scheduled c policy args outside tags task w.memory) (law : Certificate c)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Hosted.total bond task host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy task (w,host) ticks admit = .ok (last,v,after)) :
    ∃ later, Extends w.memory tags v.memory later ∧ Authorized later driver p cfg policy admit task (w,host) ticks ∧
      Scheduled c policy args outside later last v.memory ∧ Hosted.Trace driver p cfg policy task w host last v after ∧
      Arena.Balance (Hosted.total bond task host) w.memory (Hosted.total bond last after) v.memory := by
  induction ticks generalizing tags task w host with
  | nil => cases ran; exact ⟨tags,.same rfl,trivial,s,.empty,Arena.same (fun _ => rfl)⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,step,more⟩ := Result.bind_ok ran
    have selected := s.forest.event law.control answers step
    obtain ⟨_,grown,next,kept⟩ := s.step law selected accounted funds
    obtain ⟨_,later,allowed,done,trace,last⟩ := ih next (kept.funded funds) more
    have final_ := grown.trans later
    have current := final_.needs s.store (s.access law)
    exact ⟨_,final_,⟨current,fun _ _ hit => by cases step.symm.trans hit; exact allowed⟩,done,.step selected trace,kept.trans last⟩

/-- Every finite schedule prefix has a single coherent assignment of
    element types to issued arena IDs. All workers, including nested
    calls, are authorized by the original typed store and entry credits.
    New allocations extend the assignment in the actual issue order. -/
theorem Certificate.authorized (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args w.memory outside) (store : Valid p.records tags w.memory)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (last,v,after)) :
    ∃ later, Extends w.memory tags v.memory later ∧
      Authorized later driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks ∧
      Scheduled c policy args outside later last v.memory ∧
      Hosted.Trace driver p cfg policy (Execution.start c.root args banks) w host last v after ∧
      Arena.Balance (fun a => a.frame args + bond host a) w.memory (Hosted.total bond last after) v.memory := by
  have cost : Hosted.total bond (Execution.start c.root args banks) host = (fun a => a.frame args + bond host a) :=
    funext fun a => congrArg (· + bond host a) (a.entry c.root args)
  rw [←cost]
  exact (law.start typed initial store).path law answers accounted (by rw [cost]; exact funds) ran

theorem Certificate.returned (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args w.memory outside) (store : Valid p.records tags w.memory)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit =
      .ok (.returned stop held bs,v,after)) :
    (∃ later, Extends w.memory tags v.memory later ∧ Returned p c.root args outside later stop v.memory) ∧
      Arena.Balance (fun a => a.frame args + bond host a) w.memory
        (fun a => remaining (.stop stop v.memory) a + bond after a) v.memory ∧ Ownership.Appends w.memory v.memory := by
  obtain ⟨later,grown,_,done,trace,legal⟩ := law.authorized typed initial store answers accounted funds ran
  have returned := done.returned
  obtain ⟨_,_,rfl,_⟩ := returned.result
  exact ⟨⟨later,grown,returned⟩,legal,trace.receipts⟩

theorem Certificate.execute (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (store : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held)
    (ran : Scheduler.execute p c.root args (Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) : Completed p c.root args outside tags m out.stop out.memory := by
  have observed := Schedule.executed ran
  let g := Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model
  let boot := Scheduler.privateBanks {protocols := g.shared,memory := m} (System.initial args.size).toArray c.root.decl.locals.length
  change ∃ ticks last w, Schedule.run p cfg policy (Execution.start c.root args boot.1) boot.2 ticks =
    .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory at observed
  obtain ⟨_,_,_,done,equal⟩ := observed
  have replies : Hosted.Respondent p c.names Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ bad => by cases bad
  have empty : Hosted.Accounted Hosted.closed p (fun _ _ => 0) :=
    ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ h => by cases h.reply⟩
  rw [←equal]
  obtain ⟨returned,balance,receipts⟩ := law.returned (w := boot.2) typed initial store replies empty funds
    (Hosted.ordinarySchedule (host := ()) done)
  exact ⟨returned,balance,receipts⟩

/-- Both dispatch paths used by the public reference interpreter preserve
    the same arena contract. No external provider is required. -/
theorem Certificate.callable (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args m outside) (store : Valid p.records tags m)
    (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held)
    (ran : Scheduler.callable p c.root args policy fuel m = .ok (stop,n)) :
    Completed p c.root args outside tags m stop n := by
  by_cases workers : p.procs.any Capabilities.usesSchedule = true
  · simp only [Scheduler.callable,workers,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at ran
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨out,execute,eq⟩ := Result.bind_ok ran
    cases eq
    exact law.execute typed initial store funds execute
  · exact law.serial typed initial store funds (by simpa [Scheduler.callable,workers] using ran)

end Vive.Core.Reference.Ownership.Arena.Scoped
