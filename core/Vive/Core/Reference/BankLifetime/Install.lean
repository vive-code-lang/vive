-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Direct

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World Task)
open Interleaving (hit)

variable {ss us : Slots} {rs : Array System.Row} {i : Nat} {a : Activation} {w : World}

private theorem Issuer.others (kind : Issuer i op) (raw : runOp policy ss m op = .ok out) :
    ∀ (j : Nat), i ≠ j → out.slots[j]! = ss[j]! := by
  have writes : out.slots = ss ∨ ∃ value, out.slots = ss.set! i value := by
    cases kind
    · obtain ⟨len,_,made⟩ := Result.bind_ok raw
      unfold newOwner at made
      cases req : Reference.request policy m len.toNat with
      | mk b mem =>
        cases b <;> simp [req,bind,Except.bind,pure,Except.pure] at made
        · cases made; exact .inl rfl
        · cases made; exact .inr ⟨_,rfl⟩
    · exact Reference.from_words_frame raw
  intro j ne
  rcases writes with h|⟨_,h⟩ <;> rw [h]
  exact Ownership.set_other _ _ ne

private theorem issued (others : ∀ (j : Nat), i ≠ j → us[j]! = ss[j]!) (defaultRow : System.Row) :
    let row := rs[i]?.getD defaultRow
    Evolution ss rs us (rs.set! i {row with next := row.next+1,val := .owner row.next #[]}) := by
  apply Evolution.change others
  intro r at_
  simp only [at_,Option.getD_some]
  exact ⟨rfl,Nat.le_succ _,fun _ _ _ => .inr ⟨Nat.le_refl _,Nat.lt_succ_self _⟩⟩

private theorem refused (others : ∀ (j : Nat), i ≠ j → us[j]! = ss[j]!)
    (noOwner : ∀ id xs, us[i]! = some (.owner id xs) → False) : Evolution ss rs us rs := by
  apply Retains.evolution
  intro j
  by_cases same : i = j
  · subst j
    exact fun id xs h => (noOwner id xs h).elim
  · rw [others j same]; exact .same _

theorem step_issue (kind : Issuer i op) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) : Advances a w y n t z := by
  cases raw : runOp policy a.frame.slots w.memory op with
  | error msg =>
    cases kind <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,bind,Except.bind] at ran
    all_goals split at ran <;> cases ran; exact .stays false rfl
  | ok out =>
    have rest := kind.others raw
    have made := issued (rs := a.banks) rest (System.Row.empty 0)
    have refused' := refused (rs := a.banks) rest
    cases kind <;> simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,raw,
      bind,Except.bind,pure,Except.pure] at ran
    all_goals
      split at ran
      · cases ran; exact .stays false rfl
      · split at ran
        · cases ran
          refine .next (branch out.ok) rfl rfl rfl (by simp) rfl ?_
          simp only [Later,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
          exact made
        · cases ran
          refine .next (branch out.ok) rfl rfl rfl rfl rfl ?_
          apply refused'
          intro id xs held
          rename_i no
          exact no id xs held

end Vive.Core.Reference.BankLifetime
