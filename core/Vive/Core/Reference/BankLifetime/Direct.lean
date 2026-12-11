-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Plain
import Vive.Core.Reference.BankLifetime.Targets

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World Task)
open Interleaving (hit)
open FrameOccupancy.Composition (source_slot reserve_step)

inductive Advances (a : Activation) (w : World) (yes no : Nat) : Task → World → Prop
  | wait : Advances a w yes no (.active a) w
  | next {b : Activation} {z : World}
      (edge : b.frame.pc = yes ∨ b.frame.pc = no)
      (proc : b.frame.proc = a.frame.proc) (stack : b.stack = a.stack) (saved : b.saved = a.saved)
      (width : b.banks.size = a.banks.size) (cursor : z.nextBank = w.nextBank) (later : Later a b) :
      Advances a w yes no (.active b) z

variable {a b : Activation} {w z : World} {t : Task} {i j y n : Nat}

theorem branch (tag : Bool) : (if tag then y else n) = y ∨ (if tag then y else n) = n := by
  cases tag <;> simp

theorem Advances.stays (tag : Bool) (cursor : z.nextBank = w.nextBank) :
    Advances a w y n (.active (continued a (if tag then y else n) a.frame.slots)) z :=
  .next (branch tag) rfl rfl rfl rfl cursor (.same _ _)

theorem step_ordinary (plain : ordinary op || (destinations op).isSome)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) :
    Scheduler.active p cfg policy a w = (runOp policy a.frame.slots w.memory op).map fun out =>
      (.active (continued a (if out.ok then y else n) out.slots),{w with memory := out.mem}) := by
  cases raw : runOp policy a.frame.slots w.memory op <;> cases op <;> try contradiction
  all_goals
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,continued,Except.map,bind,Except.bind,pure,Except.pure]

theorem step_plain (ok : ordinary op) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  rw [step_ordinary (by simp [ok]) site] at ran
  cases raw : runOp policy a.frame.slots w.memory op <;> simp [raw,Except.map] at ran
  obtain ⟨rfl,rfl⟩ := ran
  exact .next (branch _) rfl rfl rfl rfl rfl (retains ok raw).evolution

theorem step_targets (ok : onlyValues p a.frame.proc op) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z))
    (typed : ∀ b, t = .active b → Interleaving.Hosted.Stored p b.frame.proc b.frame.slots) : Advances a w y n t z := by
  have output : (destinations op).isSome := by cases h : destinations op <;> simp [onlyValues,h] at ok ⊢
  rw [step_ordinary (by simp [output]) site] at ran
  cases raw : runOp policy a.frame.slots w.memory op <;> simp [raw,Except.map] at ran
  obtain ⟨rfl,rfl⟩ := ran
  exact .next (branch _) rfl rfl rfl rfl rfl (targets_retain ok raw (typed _ rfl)).evolution

theorem step_move (site : a.frame.proc.code[a.frame.pc]? = some (.step (.move i j) y n))
    (left : i < a.banks.size) (right : j < a.banks.size)
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  cases got : liveAt a.frame.slots i <;>
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure] at ran
  obtain ⟨rfl,rfl⟩ := ran
  refine .next (.inl rfl) rfl rfl rfl (by simp) rfl ?_
  have moved := Evolution.move (ss := a.frame.slots) left right
  rw [source_slot got] at moved
  simpa [Later,swap,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,left,right] using moved

private theorem cleared (rs : Array System.Row) (ss : Slots) (i : Nat) (r : System.Row)
    (same : ∀ t, rs[i]? = some t → t.bank = r.bank ∧ t.next = r.next) :
    Evolution ss rs (ss.set! i none) (rs.set! i r) := by
  apply Evolution.change (fun _ diff => Ownership.set_other _ _ diff)
  intro t at_
  obtain ⟨name,cursor⟩ := same _ at_
  refine ⟨name,Nat.le_of_eq cursor,?_⟩
  rw [CallInventory.value_eq_join (ss.set! i none),Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,if_pos rfl]
  split <;> simp

/-- A successful drop clears the source and closes its bank only for a direct owner. -/
theorem dropped (site : a.frame.proc.code[a.frame.pc]? = some (.step (.drop i) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    z.nextBank = w.nextBank ∧
      t = .active (continued a y (a.frame.slots.set! i none)
        (if a.frame.proc.decl.slots[i]!.ty == Ty.owner then
          a.banks.set! i (a.banks[i]!.close?.getD a.banks[i]!) else a.banks)) := by
  cases got : liveAt a.frame.slots i <;>
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,runOp,got,bind,Except.bind,pure,Except.pure] at ran
  obtain ⟨rfl,rfl⟩ := ran
  simp [continued]

theorem step_drop (site : a.frame.proc.code[a.frame.pc]? = some (.step (.drop i) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  obtain ⟨cursor,rfl⟩ := dropped site ran
  split <;> refine .next (.inl rfl) rfl rfl rfl (by simp [continued]) cursor ?_
  · apply cleared
    intro r at_
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_,Option.getD_some]
    cases hv : r.val <;> simp [System.Row.close?,System.Row.kill,hv]
  · exact (Retains.set (by simp [Grows])).evolution

theorem step_reserve (site : a.frame.proc.code[a.frame.pc]? = some (.step (.reserve i cap) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  by_cases owner : (a.frame.proc.decl.slots[i]?.getD default).ty = Ty.owner <;>
    cases raw : runOp policy a.frame.slots w.memory (.reserve i cap) <;>
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,owner,bind,Except.bind,pure,Except.pure] at ran
  all_goals repeat' first
    | obtain ⟨rfl,rfl⟩ := ran; exact .next (branch _) rfl rfl rfl rfl rfl (reserve_retains (reserve_step raw)).evolution
    | cases ran <;> first
      | exact .stays false rfl
      | exact .next (branch _) rfl rfl rfl rfl rfl (reserve_retains (reserve_step raw)).evolution
    | split at ran

end Vive.Core.Reference.BankLifetime
