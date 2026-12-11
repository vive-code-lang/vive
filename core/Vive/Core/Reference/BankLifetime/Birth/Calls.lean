-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallStep
import Vive.Core.Reference.BankLifetime.Birth.Tree

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open Scheduler (Activation)
open Table (Flow)
open Interleaving (hit)
variable {p : Checked} {a : Activation}

theorem requested_eq (at_ : Machine.findProc p name = .ok q) : requested p name = vacancies q := by
  unfold requested
  rw [Interleaving.Hosted.found at_]; rfl

theorem Fits.arity (h : Fits p q name ids) (selected : Machine.findProc p name = .ok callee) :
    ids.length = callee.decl.args.length := by
  have width := h.2
  rw [Interleaving.Hosted.found selected] at width
  exact Option.some.inj width.symm

theorem Body.workers {pc : Nat} (ok : Body p q) (site : q.code[pc]? = some (.step .joinStart y n))
    (found : Parallel.site q pc = .ok fork) :
    Worker p q pc fork ∧ Fits p q fork.left.name fork.left.slots ∧ Fits p q fork.right.name fork.right.slots ∧
      ∀ l r, fork.continuation l r < q.code.size := by
  have chosen := ok.operation site
  simp only [permitted,permits,found,Except.toOption,Option.any_some,decide_eq_true_eq] at chosen
  obtain ⟨_,_,⟨_,l⟩,⟨_,a,b⟩⟩ := ParallelReturn.site_calls _ _ _ found
  refine ⟨chosen,(ok.call l).1,(ok.call a).1,?_⟩
  intro lt rt
  cases lt
  · exact (ok.within b).within rt
  · exact (ok.within a).within rt

theorem Active.call (all : Covers p) (h : Active p need a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y n))
    (typed : Linked.Typed.shaped p a) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Tree p need t ∧ Path p (.active a) w t z := by
  simp only [Scheduler.active,hit site] at ran
  cases Interleaving.frame_call site ran with
  | refused _ => exact h.raw site (h.code.denied site rfl)
  | entered prepared found _ _ =>
    have code := all.body (Interleaving.Hosted.found found)
    obtain ⟨invoke,unique,grant⟩ := h.code.call site
    rw [requested_eq found] at grant
    have arity := invoke.arity found
    have allowed : ∀ i ∈ ids, i < a.banks.size := by rw [h.size]; exact invoke.1
    constructor
    · apply Tree.live
      refine ⟨code,?_,code.2.2.1,.saved h.code h.size ⟨_,_,_,site⟩ rfl ?_ h.stack⟩
      · simp [Machine.frame,Scheduler.privateBanks,arity,Proc.slots]
      · simp [Machine.frame,Scheduler.privateBanks]
    · have part := supplied (w := w) (skip := []) (wait := pending p a.frame.proc a.frame.pc)
        (saved := moveArgs a.frame.slots ids) code arity grant (unique.singular typed) allowed (by simp [Away]) (picked prepared) (prepare_size prepared) (by
          intro i out
          simp only [List.nil_append] at out
          rw [moveArgs_value,if_neg out])
      simp only [List.nil_append] at part
      exact (part.left (callers p a.stack a.saved)).trans Flow.assoc

theorem Active.ret (h : Active p need a) (site : a.frame.proc.code[a.frame.pc]? = some (.ret tag))
    (typed : Linked.Each (Linked.Typed.shaped p) t) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Tree p need t ∧ Path p (.active a) w t z := by
  simp only [Scheduler.active,hit site] at ran
  have chain := h.stack
  cases Interleaving.frame_return site ran with
  | returned stack =>
    rw [stack] at chain
    generalize saves : a.saved = saved at chain
    cases chain with
    | root room =>
      refine ⟨.returned room,?_⟩
      simp only [Path,tracked,current,stack,saves,callers]
      exact Flow.unpad.trans discharged
  | @resumed k ks s ss _ stack saves _ =>
    rw [stack,saves] at chain
    cases chain with
    | saved body size parked matched enough rest =>
      obtain ⟨_,_,_,at_⟩ := parked
      constructor
      · apply Tree.live
        refine ⟨body,?_,(body.within at_).within tag,?_⟩
        · simpa only [restoreArgs_size] using size
        · simpa only [restoreArgs_size] using rest
      · obtain ⟨_,pass,_⟩ := body.call at_
        obtain ⟨shrink,away⟩ := body.edge at_ tag
        have unique : Singular (restoreArgs k.caller.slots k.args (restoreParents k.parents a.frame.slots)) k.args :=
          pass.singular typed
        have shift := receive (n := w.nextBank) (rs := s.banks) (skip := []) (child := a.banks) unique away enough
          (parents k.parents a.frame.slots)
        simp only [List.nil_append] at shift
        have rest := narrow (ss := k.caller.slots) (rs := s.banks) (skip := k.args) (n := w.nextBank)
          (fun i seen => (shrink i seen).1)
        have part := ((discharged (wait := pending p a.frame.proc a.frame.pc)).join rest).trans shift
        simp only [Path,tracked,current,stack,saves,callers,matched]
        exact Flow.unassoc.trans (part.left (callers p ks ss))

theorem Active.launch (all : Covers p) (h : Active p need a) (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Tree p need t ∧ Path p (.active a) w t z := by
  cases Interleaving.launch_step (hit site) ran with
  | denied _ => exact h.raw site (h.code.denied site rfl)
  | @started fork q u _ _ _ plan qAt uAt _ =>
    obtain ⟨reservation,first,second,resume⟩ := h.code.workers site plan
    have ls := first.arity qAt
    have rs := second.arity uAt
    have l := all.body (Interleaving.Hosted.found qAt)
    have r := all.body (Interleaving.Hosted.found uAt)
    constructor
    · refine .fork (h.here rfl (Array.getElem?_eq_some_iff.mp site).1 rfl rfl rfl) resume reservation
        (.live ⟨l,?_,l.2.2.1,.root ?_⟩) (.live ⟨r,?_,r.2.2.1,.root ?_⟩) <;>
        simp [Machine.frame,Scheduler.privateBanks,Proc.slots,ls,rs]
    · have allowed : ∀ i ∈ fork.left.slots, i < a.banks.size := by rw [h.size];exact first.1
      have next : ∀ i ∈ fork.right.slots, i < a.banks.size := by rw [h.size];exact second.1
      obtain ⟨lg,rg,_⟩ := reservation
      rw [requested_eq qAt] at lg
      rw [requested_eq uAt] at rg
      exact forked (s := a.frame.slots) (tail := callers p a.stack a.saved) (wait := pending p a.frame.proc a.frame.pc)
        w l r lg rg ls rs allowed next fork.separate

end Birth

end Vive.Core.Reference.BankLifetime
