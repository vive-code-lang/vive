-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Primitive

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open System (Row)
open Table (Flow)
open Scheduler (Activation World Task epoch)
open Interleaving (hit)
open FrameOccupancy.Composition (source_slot reserve_step)
variable {p : Checked} {ss us : Slots} {rs ts : Array Row} {i j y n : Nat}
variable {a : Activation} {w z : World} {t : Task} {wait next : List Nat} {loc : Nat → Nat}

private theorem mapped (rows : Maps loc ss rs us ts) (unique : ∀ i j, loc i = loc j → i = j)
    (subset : ∀ i ∈ next, loc i ∈ wait) : Flow (frame ss rs wait) n (frame us ts next) n := by
  apply Flow.reindex (fun i j => i = loc j) (fun _ _ _ p q => unique _ _ (p.symm.trans q))
  intro i u got
  obtain ⟨_,wanted,r,at_,rfl⟩ := get.mp got
  obtain ⟨old,source,carry⟩ := rows i _ at_
  have grow : Grows ss[loc i]! us[i]! := by
    intro id xs h
    obtain ⟨old,at_,_,size⟩ := carry.origin _ _ h
    exact ⟨old,at_,size⟩
  have previous := previous wanted (subset _) grow
  refine ⟨loc i,_,present (by simp) previous source,rfl,carry.name,?_,?_⟩
  · change (if loc i ∈ wait then 0 else epoch old + 1) ≤ if i ∈ next then 0 else epoch r + 1
    by_cases future : loc i ∈ wait
    · simp [future]
    have live : i ∉ next := fun e => future (subset _ e)
    obtain ⟨_,_,h⟩ := owner_of_needed wanted live
    obtain ⟨_,_,same,_⟩ := carry.origin _ _ h
    simp [same,future,live]
  · intro id ys held
    exact .inl (carry.origin _ _ held)

theorem Body.bank (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.bank op) y n))
    (size : a.banks.size = a.frame.proc.decl.slots.length) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Advanced p a w y n t z := by
  have permit : BankLifetime.bank a.frame.proc.decl a.banks.size op := by rw [size]; exact body.operation site
  simp only [Scheduler.active,hit site] at ran
  cases Interleaving.Hosted.bank_step ran with
  | advance _ _ _ =>
    obtain ⟨width,match_⟩ := bank_effect permit ran
    refine .next _ width rfl ?_
    exact mapped (loc := id) match_ (fun _ _ e => e) (fun i member => ((body.edges site _) i member).1)

theorem Body.move (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.move i j) y n))
    (size : a.banks.size = a.frame.proc.decl.slots.length) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Advanced p a w y n t z := by
  have allow := body.operation site
  simp only [permitted,permits,Bool.and_eq_true,decide_eq_true_eq,←size] at allow
  obtain ⟨⟨l,r⟩,apart⟩ := allow
  have kept : ∀ k ∈ pending p a.frame.proc y, flip i j k ∈ pending p a.frame.proc a.frame.pc := by
    intro k member
    have same := ((body.edges site true) k member).1
    have x : k ≠ i := fun h => apart k (by simp [h]) same
    have z : k ≠ j := fun h => apart k (by simp [h]) same
    simpa [flip,x,z] using same
  cases got : liveAt a.frame.slots i <;>
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure] at ran
  obtain ⟨rfl,rfl⟩ := ran
  refine .next (rows := (a.banks.set! i a.banks[j]!).set! j a.banks[i]!) true (by simp [Array.set!_eq_setIfInBounds]) rfl ?_
  have moved := Maps.move (ss := a.frame.slots) l r
  rw [source_slot got] at moved
  exact mapped (by simpa [swap,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,l,r] using moved) flip_injective kept

private theorem sameBanks (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (tag : Bool) (cursor : z.nextBank = w.nextBank) (keep : Retains a.frame.slots ss) :
    Advanced p a w y n (.active (continued a (if tag then y else n) ss)) z :=
  body.advanced site tag rfl cursor (unchanged (fun i _ => keep i))

theorem Body.choice (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step .choice y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advanced p a w y n t z := by
  simp [Scheduler.active,hit site,pure,Except.pure] at ran
  obtain ⟨rfl,rfl⟩ := ran
  exact sameBanks body site cfg.branch rfl (.same _)

theorem Body.protocol (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol service) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advanced p a w y n t z := by
  simp only [Scheduler.active,hit site] at ran
  cases Interleaving.Hosted.protocol_step ran with
  | wait => exact .wait
  | advance observed =>
    refine .next _ rfl rfl ?_
    refine Writes.flow ?_ (fun _ => body.pending_target site) (body.edges site _)
    apply unchanged
    intro i _
    cases observed <;> first | exact .same _ | exact Retains.set (by simp [Grows]) i

theorem Body.reserve (body : Body p a.frame.proc) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.reserve i cap) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advanced p a w y n t z := by
  by_cases owner : (a.frame.proc.decl.slots[i]?.getD default).ty = Ty.owner <;>
    cases raw : runOp policy a.frame.slots w.memory (.reserve i cap) <;>
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,owner,bind,Except.bind,pure,Except.pure] at ran
  all_goals repeat' first
    | obtain ⟨rfl,rfl⟩ := ran; exact sameBanks body site _ rfl (reserve_retains (reserve_step raw))
    | cases ran <;> first
      | exact body.denied site rfl
      | exact sameBanks body site _ rfl (reserve_retains (reserve_step raw))
    | split at ran

end Birth

end Vive.Core.Reference.BankLifetime
