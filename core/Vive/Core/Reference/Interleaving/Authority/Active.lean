-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Serial
import Vive.Core.Reference.Interleaving.Bank

/-! A selected activation may follow the data machine, operate on its
    bank, execute a protocol, or launch workers. In each case the grants
    at the next program counter relate to the actual shared stores. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

variable {id : Nat} {p : Checked} {plan : Plan p}

private theorem fork {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (valid : (model id).world w.protocols)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart yes no))
    (ran : Scheduler.active p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  simp only [Scheduler.active,hit site] at ran
  split at ran
  · rename_i refused
    have cond : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false := by
      simpa using (Bool.and_eq_true_iff.mp refused).2
    cases ran
    exact ⟨.active stack (point.unstarted site cond),rfl⟩
  · obtain ⟨_,_,rest⟩ := Result.bind_ok ran
    obtain ⟨s,found,rest⟩ := Result.bind_ok rest
    obtain ⟨_,left,rest⟩ := Result.bind_ok rest
    obtain ⟨_,right,rest⟩ := Result.bind_ok rest
    obtain ⟨l,ls,lframe⟩ := Result.bind_ok left
    obtain ⟨r,rs,rframe⟩ := Result.bind_ok right
    cases lframe; cases rframe
    obtain ⟨_,_,_,_,part,family,lp,rp,join⟩ := point.fork valid found (find_proc ls) (find_proc rs)
    simp only [Machine.frame,part,bind,Except.bind,pure,Except.pure,Scheduler.privateBanks] at rest
    cases rest
    exact ⟨.joining point.member stack family join (.active .root lp) (.active .root rp),rfl⟩

private theorem bank_edge (h : Provider.Observed q (.bank op) xs ok ys) :
    ok = true ∨ (Op.bank op).canTakeFailure := by
  cases h <;> first | exact .inl rfl | exact .inr rfl

private theorem absent {a : Activation} {w : World}
    (stack : Stack plan id w.protocols base q d a.frame.proc a.stack a.saved cursor)
    (point : Point plan id w.protocols d a.frame.proc a.frame.pc a.held cursor)
    (site : a.frame.proc.code[a.frame.pc]? = none)
    (ran : Scheduler.active p cfg policy a w = .ok (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  obtain ⟨member,t,held,body⟩ := point
  have empty : ¬0 < a.frame.proc.code.size := fun pos =>
    Nat.not_lt_of_ge (Array.getElem?_eq_none_iff.mp site) (body pos).1
  have fallback : a.frame.proc.code[a.frame.pc]! = .step .joinStart 0 0 := by
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site]
    rfl
  simp only [Scheduler.active,fallback] at ran
  split at ran
  · cases ran
    exact ⟨.active stack ⟨member,t,held,fun h => (empty h).elim⟩,rfl⟩
  · obtain ⟨_,_,rest⟩ := Result.bind_ok ran
    obtain ⟨s,found,_⟩ := Result.bind_ok rest
    have h := (ParallelReturn.site_calls _ _ s found).2.1
    rw [site] at h
    contradiction

theorem Ready.active_step {a : Activation} {w : World}
    (state : Ready plan id w.protocols base q (.active a) cursor) (valid : (model id).world w.protocols)
    (ran : Scheduler.active p cfg policy a w = .ok (task,v)) :
    Move plan id base q (action cfg a) w.protocols task v.protocols cursor := by
  cases state with | active stack point =>
  cases site : a.frame.proc.code[a.frame.pc]?
  · simp only [action,site]
    exact (absent stack point site ran).move valid
  rename_i ins
  have raw := ran
  simp only [Scheduler.active,hit site] at raw
  split at raw
  · simp only [action,site]
    cases Hosted.bank_step raw with
    | advance act _ _ =>
      exact Steady.move ⟨.active stack (point.next site rfl (bank_edge act)),rfl⟩ valid
  · exact point.protocol stack valid site raw
  · simp only [action,site]
    cases raw
    exact Steady.move ⟨.active stack (point.next site rfl (.inr rfl)),rfl⟩ valid
  · simp only [action,site]
    exact (fork stack point valid site ran).move valid
  · rename_i noProt _ noFork
    have inside : serial ins := by
      unfold serial
      split
      · exact (noFork _ _ rfl).elim
      · exact (noProt _ _ _ rfl).elim
      · rfl
    have clear : action cfg a = none := by
      unfold action; rw [site]; split
      · rename_i eq
        exact (noProt _ _ _ (Option.some.inj eq)).elim
      · rfl
    rw [clear]
    exact (advance stack point valid site inside raw).move valid

end Vive.Core.Reference.Interleaving.Authority
