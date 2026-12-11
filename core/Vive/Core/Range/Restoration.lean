-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame
import Vive.Analysis.ListCounts

/-! Frame effects of transferring actuals and restoring returned slots in order. -/
namespace Vive.Core.Range
open Reference Analysis

theorem set_other {s : Slots} (d : Nat) (v : Option Value) :
    ∀ j, j ∉ [d] → (s.set! d v)[j]? = s[j]? := by
  intro j h
  have ne : d ≠ j := Ne.symm (by simpa using h)
  simp [Array.set!_eq_setIfInBounds,ne]

theorem moved_other (slots : Slots) (args : List Nat) (j : Nat) (outside : j ∉ args) :
    (moveArgs slots args)[j]? = slots[j]? := by
  simp [moveArgs_slot,outside]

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

/-- An indexed formal writes the actual if no later formal replaces it. -/
theorem restore_at [Inhabited α] {positions : List Nat} {caller returned : Array α}
    (last : ListCounts.Last positions i j) (inside : i < caller.size) :
    (restoreArgs caller positions returned)[i]? = some returned[j]! := by
  have seen := restore_last_actual caller returned (positions.take j) (positions.drop (j+1)) i inside last.2
  rw [ListCounts.split_at last.1,List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp last.1).1)] at seen
  exact seen

/-- A unique argument gets its corresponding formal back. -/
theorem restore_unique [Inhabited α] {positions : List Nat} {i j : Nat} {caller returned : Array α}
    (unique : positions.Nodup) (formal : positions[j]? = some i) (inside : i < caller.size) :
    (restoreArgs caller positions returned)[i]? = some returned[j]! :=
  restore_at (ListCounts.Last.of_nodup unique formal) inside

/-- Unpassed slots and the last corresponding formals determine the entire return frame. -/
theorem restore_eq [Inhabited α] {saved returned target : Array α} {ids : List Nat}
    (same : saved.size = target.size)
    (outside : ∀ i, i < target.size → i ∉ ids → saved[i]? = target[i]?)
    (written : ∀ i j : Nat, i < target.size → ListCounts.Last ids i j →
      some returned[j]! = target[i]?) :
    restoreArgs saved ids returned = target := by
  apply Array.ext (by simpa only [restoreArgs_size] using same)
  intro i hi ht
  suffices eq : (restoreArgs saved ids returned)[i]? = target[i]? by simpa [hi,ht] using eq
  by_cases used : i ∈ ids
  · obtain ⟨j,last⟩ := ListCounts.Last.exists_of_mem used
    rw [restore_at last (same.symm ▸ ht),written _ _ ht last]
  · rw [restore_unpassed _ _ _ _ used,outside _ ht used]

/-- Projecting a restored frame only requires agreement on the passed positions. -/
theorem restore_map [Inhabited α] [Inhabited β] (f : α → β) (s : Array α) (args : List Nat) (out : Array α)
    {returned : Array β} (values : ∀ k < args.length, returned[k]! = f out[k]!) :
    (restoreArgs s args out).map f = restoreArgs (s.map f) args returned := by
  symm
  apply restore_eq (by simp [restoreArgs_size])
  · intro i _ outside
    rw [Array.getElem?_map,Array.getElem?_map,restore_unpassed _ _ _ _ outside]
  · intro i j inside last
    rw [Array.getElem?_map,restore_at last (by simpa [restoreArgs_size] using inside),
      values j (List.getElem?_eq_some_iff.mp last.1).1]
    rfl

/-- All slots vacated on entry receive a write on return. -/
theorem restore_moved (s values : Slots) (xs : List Nat) :
    restoreArgs (moveArgs s xs) xs values = restoreArgs s xs values := by
  apply restore_eq (by rw [moveArgs_size,restoreArgs_size])
  · intro i _ away
    rw [moved_other _ _ _ away,restore_unpassed _ _ _ _ away]
  · intro i j inside last
    rw [restore_at last (by rwa [restoreArgs_size] at inside)]

/-- All formals at one actual agree on the projected value. This covers
    repeated arguments and an actual outside the saved frame. -/
theorem restore_observation (proj : Option Value → α) (s returned : Slots) (args : List Nat)
    (same : ∀ j, (i,j) ∈ args.zipIdx → proj returned[j]! = proj s[i]!) :
    ((restoreArgs (moveArgs s args) args returned)[i]?).map proj = (s[i]?).map proj := by
  by_cases passed : i ∈ args
  · by_cases inside : i < s.size
    · obtain ⟨j,last⟩ := ListCounts.Last.exists_of_mem passed
      rw [restore_moved,restore_at last inside,getElem?_pos s i inside,←getElem!_pos s i inside]
      exact congrArg some (same j (List.mem_zipIdx_iff_getElem?.mpr last.1))
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt inside),Array.getElem?_eq_none]
      simpa [restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt inside
  · rw [call_other s returned args i passed]

theorem restore_preserves_slot (s returned : Slots) (args : List Nat)
    (same : ∀ j, (i,j) ∈ args.zipIdx → returned[j]! = s[i]!) :
    (restoreArgs (moveArgs s args) args returned)[i]? = s[i]? := by
  simpa using restore_observation id s returned args same

/-- Returning the target's passed slots recovers the target when all other slots are unchanged. -/
theorem restore_gathered [Inhabited α] {saved target : Array α} {ids : List Nat}
    (same : saved.size = target.size)
    (outside : ∀ i, i < target.size → i ∉ ids → saved[i]? = target[i]?) :
    restoreArgs saved ids (gatherArgs target ids) = target := by
  apply restore_eq same outside
  intro i j inside last
  rw [gatherArgs_value target _ last.1,getElem!_pos target i inside,getElem?_pos target i inside]

theorem restore_gather [Inhabited α] (saved : Array α) (ids : List Nat) :
    restoreArgs saved ids (gatherArgs saved ids) = saved :=
  restore_gathered rfl (fun _ _ _ => rfl)

end Vive.Core.Range
