-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Check.Flow.Edits

/-! Source transfers with a list of fields or loans. Each step preserves
    untouched positions. A partitioned state arises at its original
    nominal home when all fields have been assigned place homes. -/

namespace Vive.Core.Check.Flow.Edits

open Result

theorem endLoans : Ensures (Both c (.endLoans xs) s) (transfer c pc held s (.endLoans xs)) := by
  dsimp only [transfer]
  apply unchanged
  apply with_result
  intro _ _
  apply out
  exact Edited.mark_all .refl (by simp) false

theorem cleanup : Ensures (Both c (.bank .cleanup) s) (transfer c pc held s (.bank .cleanup)) := by
  dsimp only [transfer]
  apply unchanged
  simp only [bind_pure]
  apply loop Edited.refl
  rintro ⟨slot,i⟩ _ row ok
  simp only
  split
  · apply with_result
    intro _ _
    exact out (ok.mark rfl false)
  exact out ok

local macro "progress" : tactic => `(tactic|
  repeat' first
    | exact failed
    | apply out
    | apply with_result; intro _ _
    | exact Edited.refl
    | assumption
    | apply Edited.mark
    | apply Edited.put
    | exact borrowed_ordinary (by assumption)
    | rfl
    | split)

theorem inject : Ensures (Both c (.inject dst tag xs) s) (transfer c pc held s (.inject dst tag xs)) := by
  let op : Op := Operation.inject dst tag xs
  have target : touches op dst := by simp [op]
  have moved : Edited c op s (moveFields s dst xs) :=
    Edited.mark_all (Edited.mark .refl target false) (by intro i hi; simp [op,hi]) false
  dsimp only [transfer]
  apply unchanged
  progress

theorem pack : Ensures (Both c (.pack dst xs) s) (transfer c pc held s (.pack dst xs)) := by
  let op : Op := Operation.pack dst xs
  have target : touches op dst := by simp [op]
  have moved : Edited c op s (moveFields s dst xs) :=
    Edited.mark_all (Edited.mark .refl target false) (by intro i hi; simp [op,hi]) false
  dsimp only [transfer]
  apply unchanged
  progress

theorem caseOf : Ensures (Both c (.caseOf src tag fields b) s) (transfer c pc held s (.caseOf src tag fields b)) := by
  cases b
  · let op : Op := Operation.caseOf src tag fields false
    have target : touches op src := by simp [op]
    dsimp only [transfer]
    apply unchanged
    apply with_result; intro _ _
    apply with_result; intro _ _
    simp only [bind_pure]
    apply loop (Edited.mark .refl target false)
    intro k hk live edit
    have member : touches op k := by simp [op,hk]
    progress
  let op : Op := Operation.caseOf src tag fields true
  dsimp only [transfer]
  apply unchanged
  apply with_result; intro _ _
  apply with_result; intro _ _
  apply fold Edited.refl
  intro k hk live edit
  have member : touches op k := by simp [op,hk]
  progress

end Vive.Core.Check.Flow.Edits
