-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operations

/-! Frame effects of transferring actuals and restoring returned slots in order. -/
namespace Vive.Core.Range
open Reference

/-- A gathered formal reads its corresponding caller slot. -/
theorem gather_actual [Inhabited α] {s : Array α} {ids : List Nat} {i j : Nat}
    (actual : ids[j]? = some i) : (gatherArgs s ids)[j]? = some s[i]! := by
  simp [gatherArgs,actual]

theorem set_other {s : Slots} (d : Nat) (v : Option Value) :
    ∀ j, j ∉ [d] → (s.set! d v)[j]? = s[j]? := by
  intro j h
  have ne : d ≠ j := Ne.symm (by simpa using h)
  simp [Array.set!_eq_setIfInBounds,ne]

theorem moved_other (slots : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (moveArgs slots args)[j]? = slots[j]? := by
  induction args generalizing slots with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons,not_or] at outside
    change (moveArgs (slots.set! a none) rest)[j]? = slots[j]?
    rw [ih _ outside.2]
    simp [Array.set!_eq_setIfInBounds, Ne.symm outside.1]

theorem assigned_other (slots : Array β) (pairs : List (Nat × α)) (value : α → β)
    (outside : ∀ p ∈ pairs, p.1 ≠ j) :
    (pairs.foldl (fun (s : Array β) (i,k) => s.set! i (value k)) slots)[j]? = slots[j]? := by
  induction pairs generalizing slots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x h => outside x (List.mem_cons_of_mem _ h))]
    obtain ⟨i,k⟩ := p
    have ne := outside (i,k) (by simp)
    simpa [Array.set!_eq_setIfInBounds] using
      (Array.getElem?_setIfInBounds_ne (xs := slots) (a := value k) ne)

/-- Restoring arbitrary returned formals leaves an unpassed caller slot alone. -/
theorem restore_unpassed [Inhabited α] (saved returned : Array α) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (restoreArgs saved args returned)[j]? = saved[j]? := by
  rw [restoreArgs, assigned_other]
  intro p h eq
  apply outside
  rw [← eq]
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

/-- Actual values returned by a callee are arbitrary. Only its passed slots can
    change caller observations after a successful or a refused call. -/
theorem call_other (slots returned : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (restoreArgs (moveArgs slots args) args returned)[j]? = slots[j]? := by
  rw [restore_unpassed _ _ _ _ outside, moved_other _ _ _ outside]

/-- With repeated actuals, only the last corresponding formal determines the restored slot. -/
theorem restore_last_actual [Inhabited α] (saved returned : Array α) (front later : List Nat) (slot : Nat)
    (inside : slot < saved.size) (last : slot ∉ later) :
    (restoreArgs saved (front ++ slot :: later) returned)[slot]? = some returned[front.length]! := by
  let prior := restoreArgs saved front returned
  have fits : slot < prior.size := by simpa only [prior, restoreArgs_size] using inside
  rw [restoreArgs, List.zipIdx_append, List.foldl_append, Nat.zero_add, List.zipIdx_cons, List.foldl_cons]
  change ((later.zipIdx (front.length + 1)).foldl (fun (s : Array α) (i,k) => s.set! i returned[k]!)
    (prior.set! slot returned[front.length]!))[slot]? = _
  rw [assigned_other]
  · simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt fits]
  · intro pair member same
    exact last (same ▸ List.fst_mem_of_mem_zipIdx member)

/-- When actuals are distinct, each one gets its corresponding formal back. -/
theorem restore_unique [Inhabited α] {positions : List Nat} {i j : Nat} {caller returned : Array α} (unique : positions.Nodup)
    (formal : positions[j]? = some i) (inside : i < caller.size) :
    (restoreArgs caller positions returned)[i]? = some returned[j]! := by
  obtain ⟨valid,atIndex⟩ := List.getElem?_eq_some_iff.mp formal
  have layout : positions = positions.take j ++ i :: positions.drop (j+1) := by
    conv => lhs; rw [← List.take_append_drop j positions,List.drop_eq_getElem_cons valid,atIndex]
  rw [layout] at unique ⊢
  have last := (List.pairwise_append.mp unique).2.1
  have alone : i ∉ positions.drop (j+1) := (List.nodup_cons.mp last).1
  rw [restore_last_actual _ _ _ _ _ inside alone,List.length_take_of_le (Nat.le_of_lt valid)]

end Vive.Core.Range
