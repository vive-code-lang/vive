-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Slots

/-! Derive the wrapper's intermediate reply obligations. Only the
    editor needs a public invocation contract. The lock and unlock
    obligations are consequences of the raw provider's typed bank. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open Provider (Oracle Invocation)
open Provider.Shared (Bank install)
open Dialogue (Invoked Supplied)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank} {b : Linked p q}

structure Laws (b : Linked p q) (oracle : Oracle σ) (bank : σ → Bank)
    (id : UInt64) (policy : RunPolicy) (ctx : Value) (start : σ) : Prop where
  lock : Supply b.lock.binding oracle bank id (.word 0)
  unlock : ∀ value, Supply b.unlock.binding oracle bank id value
  edit : ∀ item mem host stop m k, bank start id = .ready b.lock.binding.element (full item) →
    bank host id = .held b.lock.binding.element →
    Invocation p policy oracle b.editor.proc #[some ctx,some item] mem host stop m k →
    ∃ ok slots ctx' item', stop = .returned ok slots ∧ slots[0]! = some ctx' ∧ slots[1]! = some item'

variable (law : Laws b oracle bank id policy ctx origin)
include law

theorem Laws.took (start : Resident (bank h) id)
    (lock : Invoked p oracle (initial id ctx m policy) h b.methods.lock lockArgs stop mem k) :
    ∃ item slots, stop = .returned true slots ∧ Prefix (acquired id item) slots ∧
      bank h id = .ready b.lock.binding.element (full item) ∧ bank k = install (bank h) id (.held b.lock.binding.element) := by
  rw [b.lock.runs,initialArgs] at lock
  exact Binding.locked law.lock start lock

theorem Laws.edited (seen : Prefix (acquired id item) locked)
    (initial_ : bank origin id = .ready b.lock.binding.element (full item))
    (held_ : bank h id = .held b.lock.binding.element)
    (edit : Invoked p oracle ((initial id ctx m policy).bind locked mid) h b.methods.edit editArgs stop mem k) :
    ∃ ok slots ctx' item', stop = .returned ok slots ∧ slots[0]! = some ctx' ∧ slots[1]! = some item' := by
  rw [b.editor.runs,operands seen] at edit
  exact law.edit _ _ _ _ _ _ initial_ held_ edit

theorem Laws.gave {edited : Slots} (seen : Prefix (acquired id item) locked) (value : edited[1]! = some next)
    (unlock : Invoked p oracle (((initial id ctx m policy).bind locked mid).bind edited atEnd)
      h b.methods.unlock unlockArgs stop mem k) :
    ∃ slots, stop = .returned true slots ∧ Prefix (restored id) slots ∧
      bank h id = .held b.lock.binding.element ∧ bank k = install (bank h) id (.ready b.lock.binding.element (full next)) := by
  rw [b.unlock.runs,handoff seen value] at unlock
  rw [← b.same]
  exact Binding.unlocked (law.unlock _) unlock

theorem Laws.sufficient (start : Resident (bank origin) id) :
    Supplied p oracle b.methods.script (initial id ctx m policy) origin := by
  intro stop mem k ran
  obtain ⟨_,slots,rfl,seen,initial_,installed⟩ := law.took start ran
  refine ⟨true,slots,rfl,lockProfile seen,?_⟩
  have active : bank k id = .held b.lock.binding.element := by simp [installed,install]
  intro result mid u edit
  obtain ⟨ok,edits,_,_,rfl,context,value⟩ := law.edited seen initial_ active edit
  refine ⟨ok,edits,rfl,editProfile context value,?_⟩
  cases ok <;> intro stop mem k unlock
  all_goals
    obtain ⟨slots,rfl,restored_,_⟩ := law.gave seen value unlock
    exact ⟨true,slots,rfl,unlockProfile restored_,trivial⟩

end Vive.Core.Reference.Library.SharedCell.Edit
