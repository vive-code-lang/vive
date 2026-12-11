-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Destination

namespace Vive.Core.Destination

theorem checked_claim
    (checked : Check.transfer scope pc held s (.destination (.claim ticket view index)) = .ok (yes,no)) :
    yes = s.set! ticket (.borrowed view) ∧ no = s := by
  obtain ⟨_,accepted,result⟩ := Result.bind_ok checked
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,done⟩ := Result.bind_ok accepted
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj result)
  exact ⟨(Except.ok.inj done).symm, rfl⟩

/-- A ticket retains the arena transitively, through its precise view. -/
theorem no_early_finish (path : BorrowPath s pool ticket) :
    Check.effect p d s (.destination (.finish dst pool)) ≠ .ok result := by
  intro checked
  obtain ⟨_,accepted,_⟩ := Result.bind_ok checked
  obtain ⟨_,needed,_⟩ := Result.bind_ok accepted
  obtain ⟨_,_,available⟩ := Result.bind_ok needed
  simp [Check.requireAvailable,path.protects_root,throw] at available

/-- Either settlement consumes the ticket, and requires its exact view. -/
theorem checked_fill
    (checked : Check.transfer scope pc held s (.destination (.fill view ticket item)) = .ok (yes,no)) :
    s[ticket]! = .borrowed view ∧ yes = (s.set! ticket .vacant).set! item .vacant := by
  obtain ⟨_,accepted,result⟩ := Result.bind_ok checked
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨⟨⟩,origin,done⟩ := Result.bind_ok accepted
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj result)
  exact ⟨ScopedRecords.checkSource_ok.mp origin, (Except.ok.inj done).symm⟩

theorem checked_cancel
    (checked : Check.transfer scope pc held s (.destination (.cancel view ticket)) = .ok (yes,no)) :
    s[ticket]! = .borrowed view ∧ yes = s.set! ticket .vacant := by
  obtain ⟨_,accepted,result⟩ := Result.bind_ok checked
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨_,_,accepted⟩ := Result.bind_ok accepted
  obtain ⟨⟨⟩,origin,done⟩ := Result.bind_ok accepted
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj result)
  exact ⟨ScopedRecords.checkSource_ok.mp origin, (Except.ok.inj done).symm⟩

theorem settled_claim {cells : Array (Cell α)} (held : cells[i]? = some .reserved) (payload : Option α) :
    (claim? (settle cells i payload) i).isSome = payload.isNone := by
  have bound := (Array.getElem?_eq_some_iff.mp held).1
  cases payload <;> simp [claim?,settle,bound]

end Vive.Core.Destination
