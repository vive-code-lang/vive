-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.ActiveStep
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
    (move : LaunchStep p policy a w no (task,v)) :
    Steady plan id base q w.protocols task v.protocols cursor := by
  cases move with
  | denied off =>
    exact ⟨.active stack (point.unstarted site (Bool.or_eq_false_iff.mp off).2),rfl⟩
  | started _ found ls rs assigned =>
    obtain ⟨_,_,_,_,part,family,lp,rp,join⟩ := point.fork valid found (find_proc ls) (find_proc rs)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (assigned.symm.trans part))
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
  cases launch_step fallback ran with
  | denied _ => exact ⟨.active stack ⟨member,t,held,fun h => (empty h).elim⟩,rfl⟩
  | started _ found _ _ _ =>
    have h := (ParallelReturn.site_calls _ _ _ found).2.1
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
  have located {i : Instr} (here : a.frame.proc.code[a.frame.pc]! = i) :
      a.frame.proc.code[a.frame.pc]? = some i := by
    rw [hit site] at here
    rw [site,here]
  cases Interleaving.active_step ran with
  | bank atPC step =>
    have site := located atPC
    simp only [action,site]
    cases Hosted.bank_step step with
    | advance act _ _ =>
      exact Steady.move ⟨.active stack (point.next site rfl (bank_edge act)),rfl⟩ valid
  | protocol atPC step => exact point.protocol stack valid (located atPC) step
  | choice atPC =>
    have site := located atPC
    simp only [action,site]
    exact Steady.move ⟨.active stack (point.next site rfl (.inr rfl)),rfl⟩ valid
  | fork atPC step =>
    have site := located atPC
    simp only [action,site]
    exact (fork stack point valid site step).move valid
  | frame step plain =>
    rw [hit site] at plain
    have facts : serial ins ∧ action cfg a = none := by
      unfold action
      rw [site]
      cases ins <;> try exact ⟨rfl,rfl⟩
      case step op _ _ => cases op <;> first | contradiction | exact ⟨rfl,rfl⟩
    rw [facts.2]
    exact (advance stack point valid site facts.1 step).move valid

end Vive.Core.Reference.Interleaving.Authority
