-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Bank

/-! Read the two public blocking operations as direct transfers of
    a value between a holder and one bank entry. The postconditions
    refer to the original handle and the actual physical result slots. -/
namespace Vive.Core.Reference.Library.SharedCell

open Provider.Shared (Bank install)
open Provider (Execution Oracle)
open Dialogue (visible)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank}

def acquired (id : UInt64) (item : Value) : Slots := #[none,some (guardValue id),some item]
def restored (id : UInt64) : Slots := #[none,none,some (handle id)]

private theorem reveal {want : Slots} (obs : visible want.size stop = .returned ok want) :
    ∃ raw, stop = .returned ok raw ∧ Prefix want raw := by
  cases stop with
  | fault => contradiction
  | returned tag raw =>
    obtain ⟨rfl,got⟩ := Machine.Stop.returned.inj obs
    exact ⟨raw,rfl,congrArg Array.toList got⟩

theorem Binding.locked {c : Binding p q (.lock true)}
    (s : Supply c oracle bank id (.word 0)) (source : Resident (bank h) id)
    (ran : Execution p policy oracle (Machine.frame q #[some (handle id),none,none]) [] m h stop mem k) :
    ∃ item slots, stop = .returned true slots ∧ Prefix (acquired id item) slots ∧
      bank h id = .ready c.element (full item) ∧ bank k = install (bank h) id (.held c.element) := by
  obtain ⟨n,out,t,change_,got,_⟩ := (Binding.returns (policy := policy) s (fun _ => source)).mp ⟨_,ran,rfl⟩
  have ok := t.terminal rfl
  rw [ok] at got change_
  rw [← c.body.arity true] at got
  let v := (Operation.lock true).receive (.word 0) out
  obtain ⟨slots,tag,content⟩ := reveal (want := acquired id v) got
  exact ⟨v,slots,tag,content,change_⟩

theorem Binding.unlocked {c : Binding p q .unlock} (s : Supply c oracle bank id item)
    (ran : Execution p policy oracle (Machine.frame q #[some (guardValue id),some item,none]) [] m h stop mem k) :
    ∃ slots, stop = .returned true slots ∧ Prefix (restored id) slots ∧
      bank h id = .held c.element ∧ bank k = install (bank h) id (.ready c.element (full item)) := by
  obtain ⟨n,out,t,change_,got,_⟩ := (Binding.returns (policy := policy) s (fun no => by cases no)).mp ⟨_,ran,rfl⟩
  have ok := t.terminal rfl
  rw [ok] at got change_
  simp only [Operation.receive,ok,if_true] at change_
  rw [← c.body.arity true] at got
  obtain ⟨slots,tag,content⟩ := reveal (want := restored id) got
  exact ⟨slots,tag,content,change_⟩

/-- A try-lock on a held or closed identity restores the input
    share on every reply. The logical bank is unchanged. -/
theorem Binding.busy {c : Binding p q (.lock false)} (s : Supply c oracle bank id (.word 0))
    (busy : ∀ ty v, bank h id ≠ .ready ty v)
    (ran : Returned p q (.lock false) oracle policy id (.word 0) m h stop mem k) :
    stop = .returned false #[some (handle id),none,none] ∧ bank k = bank h := by
  obtain ⟨_,out,_,change_,got,_⟩ := (Binding.returns s (fun _ t v hit => (busy t v hit).elim)).mp ran
  cases ok : out.ok <;> rw [ok] at got change_
  · exact ⟨got,change_⟩
  · exact (busy _ _ change_.1).elim

end Vive.Core.Reference.Library.SharedCell
