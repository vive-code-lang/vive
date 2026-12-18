-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement
import Vive.Core.Check.Flow.Edits

/-! Issuance keeps an orphan's loan in place. Successful retirement
    agrees with the independent rule on every eligible slot. -/
namespace Vive.Core.Check.Flow.Retirement

abbrev Productive := WindowOrigins.Relocatable

theorem orphan {xs : List Nat} (member : i ∈ xs) (on : Active f (Typing.endingSlots op) i)
    (vacant : WindowOrigins.checkedSources types (Typing.scheduled op) f (Typing.endingSlots op) i = []) :
    ∃ s, retireWindows types xs f op = some s ∧ s.val[i]! = f[i]! := by
  unfold retireWindows rebaseWindow
  dsimp only
  apply WindowOrigins.sweep_writes member on
  simp [vacant]

theorem agree (g : Typing.Env) (f : Live) (op : Op)
    (valid : Productive g.slots (Typing.scheduled op) f (Typing.endingSlots op) (Typing.returnedWindows g)) :
    WindowOrigins.image (retireWindows g.slots (Typing.returnedWindows g) f op) = Typing.retire g f op := by
  apply Array.ext_getElem?
  intro i
  simp only [retireWindows,rebaseWindow,Typing.retire,WindowOrigins.sweep_at]
  split <;> try rfl
  rename_i hit
  have ok := valid i hit.1 hit.2
  have same := WindowOrigins.checked_eq ok
  rw [same] at ok ⊢
  cases roots : WindowOrigins.sources f (Typing.endingSlots op) i with
  | nil => contradiction
  | cons first rest => simp [roots,WindowOrigins.state]

end Vive.Core.Check.Flow.Retirement
