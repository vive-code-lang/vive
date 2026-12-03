-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Tree

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open Scheduler (Activation)
open Table (Flow)
open Interleaving (hit)
variable {p : Checked} {a : Activation}

theorem Active.call (all : Covers p) (h : Active p need a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y n))
    (typed : Linked.Typed.shaped p a) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Tree p need t ∧ Path p (.active a) w t z := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  obtain ⟨_,enter,ran⟩ := Result.bind_ok ran
  obtain ⟨result,prepared,next⟩ := Result.bind_ok enter
  cases result with
  | none =>
    cases next
    have ws : ws.isEmpty = false := by simpa using Interleaving.refusedWindow prepared
    simp [ws,pure,Except.pure] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact h.raw site (h.code.denied site rfl)
  | some pair =>
    obtain ⟨input,restored⟩ := pair
    obtain ⟨child,found,more⟩ := Result.bind_ok next
    split at more <;> try contradiction
    cases more
    simp only [List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,if_false,pure_bind] at ran
    obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
    cases ran
    have code := all.body (Interleaving.Hosted.found found)
    obtain ⟨invoke,unique,grant⟩ := h.code.call site
    rw [requested_eq found] at grant
    have arity := invoke.arity found
    have allowed : ∀ i ∈ ids, i < a.banks.size := by rw [h.size]; exact invoke.1
    constructor
    · apply Tree.live
      refine ⟨code,?_,code.2.2.1,.saved h.code h.size ⟨_,_,_,site⟩ rfl ?_ h.stack⟩
      · simp [Machine.frame,Scheduler.privateBanks,Scheduler.gather_size,arity,Proc.slots]
      · simp [Machine.frame,Scheduler.privateBanks,Scheduler.gather_size]
    · have part := supplied (w := w) (skip := []) (wait := pending p a.frame.proc a.frame.pc)
        (saved := moveArgs a.frame.slots ids) code arity grant (unique.singular typed) allowed (by simp [Away]) (picked prepared) (prepare_size prepared) (by
          intro i out
          simp only [List.nil_append] at out
          rw [Ownership.move_at,if_neg out])
      simp only [←CallSlots.gather_eq,List.nil_append] at part
      exact (part.left (callers p a.stack a.saved)).trans Flow.assoc

theorem Active.ret (h : Active p need a) (site : a.frame.proc.code[a.frame.pc]? = some (.ret tag))
    (typed : Linked.Each (Linked.Typed.shaped p) t) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Tree p need t ∧ Path p (.active a) w t z := by
  have chain := h.stack
  cases stack : a.stack <;> cases saves : a.saved <;> rw [stack,saves] at chain
  all_goals
    simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,stack,saves,pure_bind] at ran
    cases chain
  case root room =>
    cases ran
    refine ⟨.returned room,?_⟩
    simp only [Path,tracked,current,stack,saves,callers]
    exact Flow.unpad.trans discharged
  case saved k ks s ss body parked enough size matched rest =>
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    cases ran
    obtain ⟨_,_,_,at_⟩ := parked
    constructor
    · apply Tree.live
      refine ⟨body,?_,(body.within at_).within tag,?_⟩
      · simpa only [Scheduler.restore_size] using size
      · simpa only [Scheduler.restore_size] using rest
    · obtain ⟨_,pass,_⟩ := body.call at_
      obtain ⟨shrink,away⟩ := body.edge at_ tag
      have unique : Singular (CallSlots.restore k.caller.slots k.args (restoreParents k.parents a.frame.slots)) k.args := by
        rw [←CallSlots.restore_eq]
        exact pass.singular typed
      have shift := receive (n := w.nextBank) (rs := s.banks) (skip := []) (child := a.banks) unique away enough
        (parents k.parents a.frame.slots)
      simp only [←CallSlots.restore_eq,List.nil_append] at shift
      have rest := narrow (ss := k.caller.slots) (rs := s.banks) (skip := k.args) (n := w.nextBank)
        (fun i seen => (shrink i seen).1)
      have part := ((discharged (wait := pending p a.frame.proc a.frame.pc)).join rest).trans shift
      simp only [Path,tracked,current,stack,saves,callers,matched]
      exact Flow.unassoc.trans (part.left (callers p ks ss))

theorem Active.launch (all : Covers p) (h : Active p need a) (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Tree p need t ∧ Path p (.active a) w t z := by
  simp only [Scheduler.active,hit site] at ran
  split at ran
  · cases ran
    exact h.raw site (h.code.denied site rfl)
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨fork,plan,ran⟩ := Result.bind_ok ran
  obtain ⟨_,left,ran⟩ := Result.bind_ok ran
  obtain ⟨_,right,ran⟩ := Result.bind_ok ran
  obtain ⟨q,qAt,done⟩ := Result.bind_ok left
  obtain ⟨u,uAt,built⟩ := Result.bind_ok right
  cases done
  cases built
  obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
  cases ran
  obtain ⟨reservation,first,second,resume⟩ := h.code.workers site plan
  have ls := first.arity qAt
  have rs := second.arity uAt
  have l := all.body (Interleaving.Hosted.found qAt)
  have r := all.body (Interleaving.Hosted.found uAt)
  constructor
  · refine .fork (h.here rfl (Array.getElem?_eq_some_iff.mp site).1 rfl rfl rfl) resume reservation
      (.live ⟨l,?_,l.2.2.1,.root ?_⟩) (.live ⟨r,?_,r.2.2.1,.root ?_⟩) <;>
      simp [Machine.frame,Scheduler.privateBanks,Scheduler.gather_size,Proc.slots,ls,rs]
  · have allowed : ∀ i ∈ fork.left.slots, i < a.banks.size := by rw [h.size];exact first.1
    have next : ∀ i ∈ fork.right.slots, i < a.banks.size := by rw [h.size];exact second.1
    obtain ⟨lg,rg,_⟩ := reservation
    rw [requested_eq qAt] at lg
    rw [requested_eq uAt] at rg
    have flow := forked (s := a.frame.slots) (tail := callers p a.stack a.saved) (wait := pending p a.frame.proc a.frame.pc)
      w l r lg rg ls rs allowed next fork.separate
    simp only [←CallSlots.gather_eq] at flow
    exact flow

end Birth

end Vive.Core.Reference.BankLifetime
