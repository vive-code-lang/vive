-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Forest
import Vive.Core.Reference.Interleaving.Closed

namespace Vive.Core.Reference.Ownership.Arena.Linear
open Interleaving
open Scheduler (Task World)
open FrameOccupancy.Composition (Inputs Outputs)

variable {c : Arena.Certificate src p entry}

def Closed (m : Memory) := ∀ i : Nat, m.arenas[i]? = none

theorem Closed.empty : Closed {} := by simp [Closed]

theorem Closed.noPending (h : Closed m) (a : Asset) : pending a m = 0 :=
  weight.zero _ (by intro i _; rw [h]; rfl)

theorem Closed.noHandles (h : Closed m) (a : Asset) : handles a m = 0 :=
  weight.zero _ (by intro i _; rw [h]; rfl)

theorem Closed.balanced (before : Closed m) (after : Closed n) (step : Arena.Balance s m t n) :
    Ownership.Balance s m t n := by
  simpa only [Arena.Balance,before.noPending,before.noHandles,after.noPending,after.noHandles,Nat.add_zero] using step

def Reserved (p : Checked) (q : CheckedProc) (task : Task) (m : Memory) :=
  ∃ stage, Ledger stage m (holdings p q task)

/-- In every reachable state with a live arena, exactly one frame
    owns the arena, all live views name it, and every reserved cell
    accounts for exactly one ticket among the active and parked slots. -/
theorem Reserved.tickets {id : Nat} (state : Reserved p q task mem) (pool : mem.arenas[id]? = some xs) :
    (∀ j : Nat, j ≠ id → mem.arenas[j]? = none) ∧
    holdings p q task (some id) .invalid = 0 ∧ holdings p q task (some id) .owner = 1 ∧
    ∀ i : Nat, holdings p q task (some id) (.ticket i) = if reserved xs i then 1 else 0 := by
  obtain ⟨_,valid⟩ := state
  cases valid.present pool
  exact ⟨fun j outside => by simp [valid.stores,known,outside],
    valid.exact_ .invalid,valid.exact_ .owner,fun i => valid.exact_ (.ticket i)⟩

theorem Certificate.closedExit (law : Certificate c) (returned : Outputs p.records c.root.decl args ok slots)
    (precise : Ledger stage m (count c.root.decl slots)) : Closed m := by
  have free := (law.localSlots ⟨⟨_,c.included,c.resolved⟩,c.local_⟩).exit returned
  have all := precise.exact_ .owner
  simp only [free.zero law.root,nothing] at all
  cases stage
  · exact precise.stores
  · contradiction

theorem Certificate.recovered (law : Certificate c) (done : Forest c policy c.root args (.returned stop held banks))
    (valid : Reserved p c.root (.returned stop held banks) m) :
    Closed m ∧ ∃ tag slots, stop = .returned tag slots ∧ Outputs p.records c.root.decl args tag slots := by
  cases done with | done _ returned _ =>
    obtain ⟨_,precise⟩ := valid
    exact ⟨law.closedExit returned.2 precise,_,_,rfl,returned.2⟩

private theorem Certificate.path (law : Certificate c) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (live_ : Forest c policy q args task)
    (claims : Reserved p q task w.memory) (world : Valid p.records (fun _ => law.ty) w.memory)
    (funds : Hosted.total bond task host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy task (w,host) ticks admit = .ok (last,v,after)) :
    Authorized (fun _ => law.ty) driver p cfg policy admit task (w,host) ticks ∧ Reserved p q last v.memory := by
  induction ticks generalizing task w host with
  | nil => cases ran; exact ⟨trivial,claims⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,step,more⟩ := Result.bind_ok ran
    have selected := live_.event law.control answers step
    obtain ⟨stage,h⟩ := claims
    have only : Alone law.issuers q.decl nothing := fun _ => rfl
    have access := law.needs live_ h only
    obtain ⟨advanced,middle,balanced⟩ := Arena.event selected law.control accounted live_ access world (by omega)
    obtain ⟨next,ledger,_⟩ := law.event selected live_ h only
    obtain ⟨rights,final⟩ := ih advanced ⟨next,ledger⟩ middle (balanced.funded funds) more
    exact ⟨⟨access,fun _ _ hit => by cases step.symm.trans hit; exact rights⟩,final⟩

/-- The checked graph establishes reservation authority for every
    successful prefix. The premises contain no ticket or arena facts
    about intermediate states, interleavings or returned values. -/
theorem Certificate.authorized (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (last,v,after)) :
    Authorized (fun _ => law.ty) driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks ∧
    Reserved p c.root last v.memory := by
  have first : Began c c.root args := ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩
  have start : Forest c policy c.root args (Execution.start c.root args banks) :=
    .active ⟨first,first.enter,⟨_,.root,.entry⟩⟩
  have free := (law.localSlots ⟨first.proc,c.local_⟩).entry typed
  have claims : Reserved p c.root (Execution.start c.root args banks) w.memory :=
    ⟨none,empty_,fun k => by
      simp [holdings,Execution.start,worker,pile,Machine.frame,plus,free.zero law.root,nothing,expected]⟩
  refine law.path answers accounted start claims (by intro i _ hit; rw [empty_ i] at hit; contradiction) ?_ ran
  simpa [Hosted.total,Hosted.held,Interleaving.contents,heldSlots,Execution.start,Machine.frame,Asset.entry,empty_.noPending] using funds

theorem Certificate.parallel (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (last,v,after)) :
    Forest c policy c.root args last ∧ Hosted.Trace driver p cfg policy (Execution.start c.root args banks) w host last v after ∧
    Reserved p c.root last v.memory ∧ Valid p.records (fun _ => law.ty) v.memory ∧
    Arena.Balance (fun a => a.frame args + bond host a) w.memory (Hosted.total bond last after) v.memory := by
  obtain ⟨rights,valid⟩ := law.authorized typed empty_ answers accounted funds ran
  obtain ⟨live_,trace,state⟩ := c.parallel law.control typed (by intro i _ hit; rw [empty_ i] at hit; contradiction)
    answers accounted (by simpa [empty_.noPending] using funds) rights ran
  exact ⟨live_,trace,valid,state⟩

theorem Certificate.returned (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit =
      .ok (.returned stop held bs,v,after)) :
    Closed v.memory ∧ ∃ ok slots, stop = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots ∧
      Ownership.Balance (fun a => a.frame args + bond host a) w.memory (fun a => a.frame slots + bond after a) v.memory := by
  obtain ⟨live_,_,valid,_,kept⟩ := law.parallel typed empty_ answers accounted funds ran
  obtain ⟨closed,_,_,rfl,output⟩ := law.recovered live_ valid
  exact ⟨closed,_,_,rfl,output,empty_.balanced closed kept⟩

/-- The ordinary interpreter supplies no provider. All capacity and
    each released or live owner are accounted for at either return. -/
theorem Certificate.execute (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed m) (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Scheduler.execute p c.root args (Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) :
    Closed out.memory ∧ ∃ ok slots, out.stop = .returned ok slots ∧ Outputs p.records c.root.decl args ok slots ∧
      Ownership.Balance (fun a => a.frame args) m (fun a => a.frame slots) out.memory := by
  have observed := Schedule.executed ran
  let g := Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model
  let boot := Scheduler.privateBanks {protocols := g.shared,memory := m} (System.initial args.size).toArray c.root.decl.locals.length
  change ∃ ticks last w, Schedule.run p cfg policy (Execution.start c.root args boot.1) boot.2 ticks =
    .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory at observed
  obtain ⟨_,_,_,done,equal⟩ := observed
  have responses : Hosted.Respondent p c.names Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have noAssets : Hosted.Accounted Hosted.closed p (fun _ _ => 0) :=
    ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ h => by cases h.reply⟩
  rw [←equal]
  exact law.returned (w := boot.2) typed empty_ responses noAssets funds (Hosted.ordinarySchedule (host := ()) done)

end Vive.Core.Reference.Ownership.Arena.Linear
