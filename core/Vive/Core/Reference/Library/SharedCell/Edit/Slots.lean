-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Method

/-! Evaluate the operands and results of the actual shared_with
    dialogue using the replies returned from its selected callees. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open Dialogue (Env itemAt)
variable {e : Env} {id : UInt64} {locked edited freed : Slots}

abbrev initial (id : UInt64) := SharedEdit.source (handle id)
abbrev lockArgs : Dialogue.Cells := #[itemAt 0 0,.vacant,.vacant]
abbrev editArgs : Dialogue.Cells := #[itemAt 1 1,itemAt 0 2]
abbrev unlockArgs : Dialogue.Cells := #[itemAt 1 1,itemAt 0 1,.vacant]
abbrev resultArgs : Dialogue.Cells := #[itemAt 0 2,itemAt 1 0]

theorem initialArgs : (initial id ctx m policy).slots lockArgs = #[some (handle id),none,none] := rfl

theorem operands (p : Prefix (acquired id v) locked) :
    ((initial id ctx m policy).bind locked mem).slots editArgs = #[some ctx,some v] := by
  change #[some ctx,some (locked[2]!.getD (.word 0))] = _
  rw [p.read 2 (by exact Nat.lt_succ_self _)]
  rfl

theorem handoff (p : Prefix (acquired id v) locked) (value : edited[1]! = some item) :
    ((e.bind locked m).bind edited mem).slots unlockArgs = #[some (guardValue id),some item,none] := by
  change #[some (locked[1]!.getD (.word 0)),some (edited[1]!.getD (.word 0)),none] = _
  rw [p.read 1 (by change 1 < 3; decide),value]
  rfl

theorem finalArgs (p : Prefix (restored id) freed) (value : edited[0]! = some ctx) :
    ((e.bind edited m).bind freed mem).slots resultArgs = #[some (handle id),some ctx] := by
  change #[some (freed[2]!.getD (.word 0)),some (edited[0]!.getD (.word 0))] = _
  rw [p.read 2 (by exact Nat.lt_succ_self _),value]
  rfl

theorem lockProfile (p : Prefix (acquired id v) locked) : (SharedEdit.lock.on true).holds args locked := by
  intro i hi
  have lt : i < 3 := hi
  rw [p.read i lt]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rfl
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem editProfile (ctx : edited[0]! = some value) (item : edited[1]! = some v) :
    (SharedEdit.edit.on ok).holds args edited := by
  simp only [SharedEdit.edit,Dialogue.Replies.on_uniform]
  intro i hi
  have lt : i < 2 := hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ⟨_,ctx⟩
  · exact ⟨_,item⟩

theorem unlockProfile (p : Prefix (restored id) freed) : (SharedEdit.unlock.on true).holds args freed := by
  intro i hi
  have lt : i < 3 := hi
  rw [p.read i lt]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rfl
  · rfl
  · exact ⟨_,rfl⟩

end Vive.Core.Reference.Library.SharedCell.Edit
