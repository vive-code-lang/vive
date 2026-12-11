-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Check.Flow.Edits

/-! A call's two exit frames can only assign its bound actuals. -/
namespace Vive.Core.Check.Flow.Edits

open Result

private def Aligned (c : TransferScope) (op : Op) (s : Live) (x : MProd Live Live) :=
  Edited c op s x.1 ∧ Edited c op s x.2

private def Bare (t : SlotState) : Prop := ordinary t

private theorem branch {a : Prop} [Decidable a] {x y : Result α}
    (yes : Ensures p x) (no : Ensures p y) : Ensures p (if a then x else y) := by split <;> assumption

private theorem borrow : Ensures Bare (borrowState d s i src field more) := by
  unfold Ensures
  exact fun _ hit => borrowed_ordinary hit

private theorem ordinaryLoan : Ensures Bare (callLoan c s available d args i formal ns) := by
  unfold callLoan
  simp only [bind_pure]
  repeat' first
    | exact failed
    | exact borrow
    | apply out; rfl
    | apply with_result; intro _ _
    | split

set_option maxHeartbeats 2000000 in
theorem call : Ensures (Both c (.call name ts args windows) s) (transfer c pc held s (.call name ts args windows)) := by
  let op : Op := .call name ts args windows
  dsimp only [transfer]
  apply with_result; intro _ _
  apply with_result; intro callee _
  apply through (mid := Aligned c op s)
  · apply loop (show Aligned c op s ⟨s,s⟩ from ⟨.refl,.refl⟩)
    rintro ⟨i,formal⟩ hi ⟨yes,no⟩ ⟨y,n⟩
    have touch : touches op i := by simp [op,(List.of_mem_zip hi).1]
    dsimp only
    repeat' first
      | exact failed
      | apply out
      | exact ordinaryLoan
      | apply branch
      | apply through (mid := Bare)
      | apply with_result
      | intro _
      | assumption
      | apply And.intro
      | apply Edited.mark
      | apply Edited.put
      | exact borrowed_ordinary (by assumption)
      | rfl
      | split
  rintro ⟨_,_⟩ ⟨a,b⟩
  exact out ⟨b,a⟩

end Vive.Core.Check.Flow.Edits
