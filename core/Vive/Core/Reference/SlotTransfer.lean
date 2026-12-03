-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallCustody

/-! Positional transfer between a caller and a no-window callee. -/
namespace Vive.Core.Reference.SlotTransfer
variable {s : Slots} {i j : Nat}

def actuals (s : Slots) (xs : List Nat) : Slots := (xs.map (s[·]!)).toArray

theorem prepare : prepareCall s xs [] = .ok (some (actuals s xs,[])) := rfl

@[simp] theorem actuals_size (s : Slots) (xs : List Nat) : (actuals s xs).size = xs.length := by simp [actuals]

theorem actuals_slot {xs : List Nat} (pos : xs[j]? = some i) (inside : i < s.size) :
    (actuals s xs)[j]? = s[i]? := by
  simp [actuals,List.getElem?_map,pos,inside,getElem!_pos s i inside]

theorem entered_slot {xs : List Nat} {q : CheckedProc} (pos : xs[j]? = some i) (inside : i < s.size) :
    (entrySlots q (actuals s xs))[j]? = s[i]? := by
  rw [entrySlots,Array.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp pos).1)]
  exact actuals_slot pos inside

def restored (s : Slots) (xs : List Nat) (out : Slots) := restoreArgs (moveArgs s xs) xs out

theorem outside (unpassed : i ∉ xs) : (restored s xs out)[i]? = s[i]? := Range.call_other _ _ _ _ unpassed

private theorem last_position {xs : List Nat} (present : i ∈ xs) :
    ∃ front later, xs = front ++ i :: later ∧ i ∉ later := by
  induction xs with
  | nil => simp at present
  | cons a xs ih =>
    by_cases again : i ∈ xs
    · obtain ⟨front,later,rfl,missing⟩ := ih again
      exact ⟨a::front,later,rfl,missing⟩
    have same : i = a := by simpa [again] using present
    exact ⟨[],xs,by simp [same],again⟩

/-- Actuals can repeat. Reference restores their positions in order,
    so a caller slot receives its last corresponding formal. -/
theorem received {xs : List Nat} {out : Slots} (present : i ∈ xs) (inside : i < s.size) :
    ∃ j : Nat, xs[j]? = some i ∧ (j < out.size → (restored s xs out)[i]? = out[j]?) := by
  obtain ⟨front,later,rfl,absent⟩ := last_position present
  refine ⟨front.length,by simp,fun room => ?_⟩
  rw [restored,Range.restore_last_actual _ _ _ _ _ (by simpa [moveArgs_size] using inside) absent]
  rw [getElem!_pos out _ room,getElem?_pos out _ room]

theorem returns_to {xs : List Nat} {out : Slots} (once : xs.count i = 1)
    (pos : xs[j]? = some i) (inside : i < s.size) (room : j < out.size) :
    (restored s xs out)[i]? = out[j]? := by
  obtain ⟨_,where_,cell⟩ := received (out := out) (List.mem_of_getElem? pos) inside
  rw [CallCustody.unique_position once where_ pos] at cell
  exact cell room

end Vive.Core.Reference.SlotTransfer
