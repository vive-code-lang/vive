-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Direct

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World)

variable {ss us : Slots} {rs : Array System.Row} {i : Nat} {a : Activation} {w : World}

theorem Issuer.others (kind : Issuer i op) (raw : runOp policy ss m op = .ok out) :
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

private theorem issued (others : ∀ (j : Nat), i ≠ j → us[j]! = ss[j]!) :
    Evolution ss rs us (rs.set! i (Scheduler.issuedRow rs[i]!)) := by
  apply Evolution.change others
  intro r at_
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_,Option.getD_some]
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
  cases kind.step site ran with
  | denied => exact .stays false rfl
  | applied out _ raw =>
    refine .next (branch out.ok) rfl rfl rfl (by simp [continued]) rfl ?_
    have rest := kind.others raw
    rcases Scheduler.issueOwner_rows a.banks i w.allocations out.slots[i]! with made | ⟨same,no⟩
    · rw [made]; exact issued rest
    · rw [same]; exact refused rest no

end Vive.Core.Reference.BankLifetime
