-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Journal
import Vive.Core.Reference.Library.SharedCell.Memory

/-! With confined host writes the public edit has exactly the
    selected editor's memory effect, including on refusal. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open Provider (Oracle)
open Provider.Shared (Bank install)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank} {b : Linked p q}

theorem Verified.update (v : Verified source b) (lock : Transport b.lock.binding oracle bank id (.word 0))
    (unlock : ∀ value, Transport b.unlock.binding oracle bank id value)
    (start : Resident (bank h) id) (typed : Input b (bank h) id ctx)
    (run : Returned p q oracle policy id ctx m h stop mem k) :
    ∃ before after updated ok slots fuel, bank h id = .ready b.lock.binding.element (full before) ∧
      Machine.exec p policy fuel (Machine.frame b.editor.proc #[some ctx,some before]) [] m = .ok (.returned ok slots,mem) ∧
      slots[0]! = some updated ∧ slots[1]! = some after ∧ stop = .returned ok #[some (handle id),some updated] ∧
      bank k = install (bank h) id (.ready b.lock.binding.element (full after)) := by
  obtain ⟨_,j⟩ := (v.returns lock.staged (fun x => (unlock x).staged) start typed).mp run
  cases j with
  | commit source take _ editor context item give stored =>
    have initial_ := lock.preserves (Operation.unborrowed (.lock true)) take
    have final := (unlock _).preserves (Operation.unborrowed .unlock) give
    simp only [answer] at initial_ final
    rw [initial_,←final] at editor
    exact ⟨_,_,_,_,_,_,source,editor,context,item,rfl,stored⟩

end Vive.Core.Reference.Library.SharedCell.Edit
