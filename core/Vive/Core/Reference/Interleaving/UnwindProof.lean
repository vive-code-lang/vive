-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Hosted
import Vive.Core.Reference.Interleaving.Unwind
import Vive.Core.Reference.Interleaving.Separation

namespace Vive.Core.Reference.Interleaving.Hosted
open FrameOccupancy
open Scheduler (Activation Task World)
open Ownership (Asset Balance)

/-- The first fault of the root task drains the active and saved frames
    in machine order. No host invocation or worker can follow it. -/
inductive Terminal (p : Checked) (policy : RunPolicy) (a : Activation) (w : World) : Task → World → Prop
  | fault (site : a.frame.proc.code[a.frame.pc]? = some .fault)
      (inventory : Destruction.Accounts (a.frame :: a.stack.map (·.caller)) entries)
      (ran : Machine.advance p policy a.frame a.stack w.memory = .ok (.stop (.fault msg) ((Destruction.total entries).apply w.memory))) :
      Terminal p policy a w (.returned (.fault msg) a.held a.banks)
        {w with memory := (Destruction.total entries).apply w.memory}

theorem Terminal.closed (stop : Terminal p policy a w last v) :
    focus path last = none ∧ run driver p cfg policy last (v,h) ticks admit = .ok (last,v,h) := by
  cases stop
  constructor
  · cases path <;> simp [focus]
  induction ticks with
  | nil => rfl
  | cons tick rest ih =>
    simp only [run,step,Scheduler.visit,pure_bind]
    exact ih

private theorem fault {a : Activation}
    (site : a.frame.proc.code[a.frame.pc]? = some .fault)
    (ran : step driver p cfg policy tick (w,h) (.active a) allow = .ok (last,v,h')) :
    Terminal p policy a w last v ∧ h' = h := by
  obtain ⟨inv,entries⟩ := Destruction.stack_accounts (a.frame :: a.stack.map Machine.Continuation.caller)
  obtain ⟨msg,released⟩ := Destruction.fault_inventory p policy a.frame a.stack w.memory site entries
  have final := Terminal.fault site entries released
  let result := Task.returned (.fault msg) a.held a.banks
  let next := {w with memory := (Destruction.total inv).apply w.memory}
  have stock : Scheduler.active p cfg policy a w = .ok (result,next) := by
    simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,released,
      bind,Except.bind,pure,Except.pure]
    rfl
  have normal := ordinaryVisit (tick := tick) (driver := driver) (host := h)
    (show Scheduler.step p cfg policy tick w (.active a) = .ok (result,next) from stock)
  simp only [step,Scheduler.visit,select,site,Bool.false_and,Bool.false_eq_true,ite_false] at ran normal
  have eq := Prod.mk.inj (Except.ok.inj (ran.symm.trans normal))
  obtain ⟨world,host⟩ := Prod.mk.inj eq.2
  exact ⟨by rw [eq.1,world]; exact final,host⟩

namespace Unwind

variable {c : Unwind source p name}

/-- An ordinary typed prefix may end at one terminal root fault. -/
inductive Prefix (c : Unwind source p name) (args : Slots) (driver : Driver σ) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) : Task → World → σ → Task → World → σ → Prop where
  | done (live : Forest source p c.frame.names policy c.proc args t) :
      Prefix c args driver cfg policy t w host t w host
  | step (live : Forest source p c.frame.names policy c.proc args t)
      (event : Event driver p cfg policy t w host u v next) (rest : Prefix c args driver cfg policy u v next last z h) :
      Prefix c args driver cfg policy t w host last z h
  | fault (live : Forest source p c.frame.names policy c.proc args (.active a))
      (clean : Terminal p policy a w u v) : Prefix c args driver cfg policy (.active a) w host u v host

private theorem runPrefix (live : Forest source p c.frame.names policy c.proc args t)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy t (w,host) ticks admit = .ok (last,v,after)) :
    Prefix c args driver cfg policy t w host last v after := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact .done live
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,one,rest⟩ := Result.bind_ok ran
    by_cases ready : Ready t
    · obtain ⟨next,event⟩ := live.advance c.control answers ready one
      exact .step live event (ih next rest)
    cases live with
    | done => exact (ready trivial).elim
    | joining input here site _ lf rf l r =>
      have branch := c.arms (stays c.control input.registered here.choose_spec.1) site
      exact (ready ⟨l.ready c.checked ⟨_,branch.1,found lf⟩,r.ready c.checked ⟨_,branch.2,found rf⟩⟩).elim
    | active input here =>
      obtain ⟨terminal,same⟩ := fault (Classical.not_not.mp ready) one
      dsimp only at rest
      rw [same,(terminal.closed (path := [])).2] at rest
      cases rest
      exact .fault (.active input here) terminal

theorem prefixes (c : Unwind source p name) (typed : Composition.Inputs p.records c.proc.decl args)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (u,v,after)) :
    Prefix c args driver cfg policy (Execution.start c.proc args banks) w host u v after := by
  have input : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  exact runPrefix (.active input ⟨_,.root,.entry⟩) answers ran

theorem Prefix.outcome (steps : Prefix c args driver cfg policy t w host u v after) :
    (Forest source p c.frame.names policy c.proc args u ∧ Trace driver p cfg policy t w host u v after) ∨
      ∃ a before, Trace driver p cfg policy t w host (.active a) before after ∧
        Forest source p c.frame.names policy c.proc args (.active a) ∧ Terminal p policy a before u v := by
  induction steps with
  | done live => exact .inl ⟨live,.empty⟩
  | fault live clean => exact .inr ⟨_,_,.empty,live,clean⟩
  | step _ event _ rest =>
    rcases rest with ⟨live,trace⟩ | ⟨_,_,trace,live,clean⟩
    · exact .inl ⟨live,.step event trace⟩
    · exact .inr ⟨_,_,.step event trace,live,clean⟩

theorem visits (steps : Prefix c args driver cfg policy t w host u v after)
    (active : focus path u = some a) : Visits source p c.frame.names policy c.proc args u := by
  rcases steps.outcome with ⟨live,_⟩ | ⟨_,_,_,_,stop⟩
  · exact live.visits c.control
  · cases stop; cases path <;> simp [focus] at active

theorem Prefix.balance (steps : Prefix c args driver cfg policy t w host u v after)
    (accounted : Accounted driver p bond) (funds : total bond t host .capacity ≤ w.memory.held) :
    Balance (total bond t host) w.memory (total bond u after) v.memory := by
  induction steps with
  | done => exact Ownership.same (fun _ => rfl)
  | fault live stop =>
    cases live with | active input here =>
      cases stop with | fault _ _ ran =>
        have spent := input.machine here (by unfold total at funds; omega) ran
        exact spent.extend _
  | step live event _ rest =>
    have spent := event.balance c.control accounted live funds
    exact spent.trans (rest (spent.funded funds))

theorem balanced (c : Unwind source p name) (typed : Composition.Inputs p.records c.proc.decl args)
    (answers : Respondent p c.frame.names driver) (accounted : Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (u,v,after)) :
    Balance (fun a => a.frame args + bond host a) w.memory (total bond u after) v.memory := by
  have init : total bond (Execution.start c.proc args banks) host = fun a => a.frame args + bond host a :=
    funext fun a => congrArg (· + bond host a) (a.entry c.proc args)
  rw [←init]
  exact (c.prefixes typed answers ran).balance accounted (by rwa [init])

private theorem Prefix.guards {k : Watch p.records} (steps : Prefix c args driver cfg policy t w host u v after)
    (rights : permissions p c.frame.names) (held : Shield k post t) (initial : valid w.memory k.view) :
    k.guards w.memory v.memory := by
  induction steps with
  | done => exact Watch.refl initial
  | fault _ stop => cases stop; exact ⟨initial,fun _ _ => rfl⟩
  | step live event _ rest =>
    obtain ⟨next,edit⟩ := event.shielded c.control rights (live.visits c.control) held initial
    exact Watch.trans edit (rest next edit.1)

theorem protectedBytes (c : Unwind source p name) (typed : Composition.Inputs p.records c.proc.decl args)
    (rights : permissions p c.frame.names) (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (u,v,after)) :
    Protected p.records c.proc args w.memory v.memory := by
  intro view known
  let k := capture p.records view c.proc args
  have initial : Shield k (k.returns c.proc args) (Execution.start c.proc args banks) :=
    Granted.start ⟨_,c.frame.root,c.resolved⟩ typed rights view known
  exact (c.prefixes typed answers ran).guards rights initial known

private theorem Prefix.separated (steps : Prefix c args driver cfg policy t w host u v after)
    (rights : permissions p c.frame.names) (plan : Partitions p c.frame.names)
    (exclusive : ExclusiveArgs p.records c.proc args)
    (initial : Captures p original (Isolated p.records) c.proc args t w.memory) :
    Workers p original (Isolated p.records) u := by
  induction steps with
  | done => exact initial.2.2
  | fault _ stop => cases stop; exact .done
  | step live event _ rest =>
    have visits := live.visits c.control
    have divided := visits.isolated plan c.control (Bool.and_eq_true_iff.mp rights).1 live.registered (fun _ => exclusive)
    exact rest (initial.step event c.control rights visits divided)

theorem separated (c : Unwind source p name) (typed : Composition.Inputs p.records c.proc.decl args)
    (rights : permissions p c.frame.names) (plan : Partitions p c.frame.names) (exclusive : ExclusiveArgs p.records c.proc args)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (u,v,after)) :
    Workers p w.memory (Isolated p.records) u :=
  (c.prefixes typed answers ran).separated rights plan exclusive (Captures.start ⟨_,c.frame.root,c.resolved⟩ typed rights)

theorem stock (c : Unwind source p name) (typed : Composition.Inputs p.records c.proc.decl args)
    (ran : Schedule.run p cfg policy (Execution.start c.proc args banks) w ticks = .ok (t,v)) :
    Prefix c args closed cfg policy (Execution.start c.proc args banks) w () t v () :=
  c.prefixes typed (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (ordinarySchedule ran)

theorem execute (c : Unwind source p name) (typed : Composition.Inputs p.records c.proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Scheduler.execute p c.proc args (Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) :
    ((∃ tag slots, out.stop = .returned tag slots ∧ Composition.Outputs p.records c.proc.decl args tag slots) ∨
      ∃ a before banks v, Visits source p c.frame.names policy c.proc args (.active a) ∧
        Terminal p policy a before (.returned out.stop out.held banks) v ∧ v.memory = out.memory) ∧
      Balance (fun a => a.frame args) m (Ownership.remaining (.stop out.stop out.memory)) out.memory := by
  have observed := Schedule.executed ran
  let g := Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model
  let boot := Scheduler.privateBanks {protocols := g.shared,memory := m} (System.initial args.size).toArray c.proc.decl.locals.length
  change ∃ ticks last w, Schedule.run p cfg policy (Execution.start c.proc args boot.1) boot.2 ticks =
    .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory at observed
  obtain ⟨_,_,_,done,equal⟩ := observed
  have visited := c.stock typed done
  have accounted : Accounted closed p (fun _ _ => 0) :=
    ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ r => by cases r.reply⟩
  have spent := visited.balance accounted (by change Asset.capacity.frame (entrySlots _ _) ≤ _; rwa [Asset.entry])
  constructor
  · rcases visited.outcome with ⟨live,_⟩ | ⟨_,_,_,live,stop⟩
    · exact .inl live.returned
    · exact .inr ⟨_,_,_,_,live.visits c.control,stop,equal⟩
  · rw [equal] at spent
    have initial : total (fun _ _ => 0) (Execution.start c.proc args boot.1) () = fun a => a.frame args :=
      funext fun a => a.entry c.proc args
    rw [initial] at spent
    cases stop : out.stop <;> rw [stop] at spent <;> exact spent

end Unwind
end Vive.Core.Reference.Interleaving.Hosted
