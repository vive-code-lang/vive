-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Exterior
import Vive.Core.Reference.FrameOccupancy.Arena.Persistence

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Interleaving
open Scheduler (Activation Task World)
open FrameOccupancy.Composition (Inputs)

variable {c : Arena.Certificate src p entry} {x : Payload} {outside : Counts}

private theorem collected_closed (collected : x.collectedAt p policy t m u n) : n.arenas[x.id]? = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hit⟩ := collected
  exact hit.2.1

/-- Until the owning frame recovers the arena, a stored payload survives
    every intermediate observation at its original index. -/
theorem Scheduled.retains (s : Scheduled c policy args outside tags task w.memory) (law : Certificate c)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Hosted.total bond task host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy task (w,host) ticks admit = .ok (last,v,after))
    (stored : x.stored w.memory) :
    Kept x driver p cfg policy admit task (w,host) ticks last (v,after) ∨
      Collected x driver p cfg policy admit task (w,host) ticks := by
  obtain ⟨_,types,allowed,_⟩ := s.path law answers accounted funds ran
  exact s.forest.retains law.control (types.valid s.store) answers accounted funds allowed ran stored

private theorem Scheduled.lent (s : Scheduled c policy args outside tags task w.memory) (law : Certificate c)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Hosted.total bond task host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy task (w,host) ticks admit = .ok (last,v,after))
    (stored : x.stored w.memory) (owns : 0 < outside (.owner ⟨x.id,ty⟩)) :
    Kept x driver p cfg policy admit task (w,host) ticks last (v,after) := by
  induction ticks generalizing tags task w host with
  | nil => cases ran; exact .here stored
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,step,more⟩ := Result.bind_ok ran
    have selected := s.forest.event law.control answers step
    obtain ⟨_,_,next,balance⟩ := s.step law selected accounted funds
    rcases Payload.event selected s.forest (s.access law) s.store stored with kept|recovered
    · exact .more stored step (ih next (balance.funded funds) more kept)
    obtain ⟨_,_,opened⟩ := next.rights.ledger.outsideOwner owns
    have remains := opened.arena
    rw [collected_closed recovered] at remains
    contradiction

/-- Select any cut in an actual hosted execution. A value present in a
    pool whose owner was lent by view persists in every state of the suffix. -/
theorem Certificate.lent (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args w.memory outside) (store : Valid p.records tags w.memory)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (past : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) pre admit = .ok (t,v,state))
    (stored : x.stored v.memory) (owns : 0 < outside (.owner ⟨x.id,ty⟩))
    (rest : Hosted.run driver p cfg policy t (v,state) ticks admit = .ok (last,after,next)) :
    Kept x driver p cfg policy admit t (v,state) ticks last (after,next) := by
  obtain ⟨_,_,_,here,_,balance⟩ := law.authorized typed initial store answers accounted funds past
  exact here.lent law answers accounted (balance.funded funds) rest stored owns

/-- A selected fill publishes the full value to its claimed index. It
    persists there or a subsequent recovery transfers it into the result
    collection. The recovery identifies an actual step of this schedule. -/
theorem Certificate.publishes (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args w.memory outside) (store : Valid p.records tags w.memory)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (past : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) pre admit = .ok (t,v,state))
    (step : Hosted.step driver p cfg policy tick (v,state) t (admit tick) = .ok (u,n,host'))
    (fill : x.filledAt p policy t v.memory u n.memory)
    (rest : Hosted.run driver p cfg policy u (n,host') ticks admit = .ok (last,after,next)) :
    Kept x driver p cfg policy admit u (n,host') ticks last (after,next) ∨
      Collected x driver p cfg policy admit u (n,host') ticks := by
  obtain ⟨_,_,_,here,_,balance⟩ := law.authorized typed initial store answers accounted funds past
  have placed := fill.stored (here.access law)
  have selected := here.forest.event law.control answers step
  obtain ⟨_,_,new,kept⟩ := here.step law selected accounted (balance.funded funds)
  exact new.retains law answers accounted (kept.funded (balance.funded funds)) rest placed

/-- If the call accepts no pool owners, every value it puts in a fresh
    pool reaches the corresponding collection before it returns. -/
theorem Certificate.delivers (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args w.memory outside) (store : Valid p.records tags w.memory)
    (borrowed : BorrowsOnly c.root.decl) (fresh : w.memory.nextArena ≤ x.id)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (past : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) pre admit = .ok (t,v,state))
    (step : Hosted.step driver p cfg policy tick (v,state) t (admit tick) = .ok (u,n,host'))
    (fill : x.filledAt p policy t v.memory u n.memory)
    (rest : Hosted.run driver p cfg policy u (n,host') ticks admit = .ok (.returned stop hold bs,after,next)) :
    Collected x driver p cfg policy admit u (n,host') ticks := by
  rcases law.publishes typed initial store answers accounted funds past step fill rest with live | retired
  · obtain ⟨_,_,_,here,_,balance⟩ := law.authorized typed initial store answers accounted funds past
    have selected := here.forest.event law.control answers step
    obtain ⟨_,_,new,held⟩ := here.step law selected accounted (balance.funded funds)
    obtain ⟨_,_,_,terminal,_⟩ := new.path law answers accounted (held.funded (balance.funded funds)) rest
    obtain ⟨_,present,_⟩ := live.endState.2
    rw [law.noFresh typed initial borrowed store terminal.returned fresh] at present
    contradiction
  · exact retired

/-- Recovering an incoming owner transfers each pre-existing payload
    unchanged at its own index before the declared consuming exit. -/
theorem Certificate.collectedInput {tag : Bool} (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (initial : Initial tags c.root.decl args w.memory outside) (store : Valid p.records tags w.memory)
    (owned : 0 < count c.root.decl args (.owner ⟨x.id,ty⟩)) (stored : x.stored w.memory)
    (exit : NoPoolExit c.root.decl tag) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit =
      .ok (.returned (.returned tag slots) held bs,after,next)) :
    Collected x driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks := by
  obtain ⟨later,grown,allowed,done,_⟩ := law.authorized typed initial store answers accounted funds ran
  have closed := law.consumed initial store grown _ owned done.returned exit
  have start := law.start typed initial store (banks := banks) (policy := policy)
  have here : Hosted.total bond (Execution.start c.root args banks) host .capacity + pending .capacity w.memory ≤ w.memory.held := by
    change Asset.capacity.frame (entrySlots _ _) + _ + _ ≤ _
    rwa [Asset.entry]
  rcases start.forest.retains law.control (grown.valid store) answers accounted here allowed ran stored with kept|published
  · obtain ⟨_,present,_⟩ := kept.endState.2
    rw [closed] at present
    contradiction
  · exact published

end Vive.Core.Reference.Ownership.Arena.Scoped
