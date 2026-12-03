-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Slots

/-! The method replies give the profiles selected by the public
    group, including the original queue returned on refusal or recovery. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

theorem queryProfile (h : Prefix (checkedArgs x flag) out) : (queried.on true).holds (raw (Cancellation.packed x.token)) out := by
  intro i hi
  change i < 2 at hi
  rw [h.read i hi]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

theorem openedProfile (h : Prefix (SharedCell.Creation.handles id_) out) : (created.on true).holds input out := by
  intro i hi
  change i < 3 at hi
  rw [h.read i hi]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

theorem closedProfile (h : Prefix (SharedCell.Creation.args jobs) out) : (created.on false).holds (SharedCell.Creation.args jobs) out := by
  intro i hi
  change i < 3 at hi
  rw [h.read i hi]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

theorem receiptProfile (h : Prefix (Recovery.result jobs) out) : (recovered.on true).holds input out := by
  intro i hi
  change i < 3 at hi
  rw [h.read i hi]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Group
