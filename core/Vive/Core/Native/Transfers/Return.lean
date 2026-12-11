-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Transfers.Preflight
import Vive.Core.Range.Restoration
import Vive.Core.Reference.Preparation

namespace Vive.Core.Native
namespace Transfers
open Reference

/-- Repeated whole operands must agree even when an address aliases a
    temporary. Projected descriptors are always restored by the caller. -/
abbrev Shared (xs : List Nat) (slot position : Nat) :=
  ∃ x ∈ xs.zipIdx, x.1 = slot ∧ x.2 ≠ position

abbrev Needs (xs : List Nat) (a : Argument) (j : Nat) :=
  a.window.isNone ∧ (a.writes = false ∨ Shared xs a.slot j)

def demands (xs : List Nat) (plan : List Argument) : List Nat :=
  plan.zipIdx.filterMap fun (a,j) => if Needs xs a j then some j else none

/-- Observe the lifted post-call state of each caller place. A direct
    argument denotes the returned value at its own address. A temporary
    leaves the descriptor in the caller unchanged. -/
def leave (s returned : Slots) (plan : List Argument) : Slots :=
  Array.ofFn fun i : Fin s.size =>
    match plan.zipIdx.find? (fun (a,_) => a.slot == i.val && a.writes) with
    | some (_,j) => returned[j]!
    | none => s[i]

def Holds (required : List Nat) (actual returned : Slots) : Prop :=
  actual.size ≤ returned.size ∧ ∀ j ∈ required, returned[j]! = actual[j]!

theorem held (keep : Holds (demands xs plan) actual returned)
    (at_ : plan[j]? = some a) (need : Needs xs a j) : returned[j]! = actual[j]! := by
  apply keep.2 j (List.mem_filterMap.mpr ⟨(a,j),List.mem_zipIdx_iff_getElem?.mpr at_,?_⟩)
  exact if_pos need

private theorem Layout.unchanged {j : Nat} (shape : Layout xs ws plan)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (keep : Holds (demands xs plan) actual returned) (pos : plan[j]? = some a)
    (skipped : a.writes = false ∨ Shared xs a.slot j) :
    (restoreParents parents returned)[j]! = s[a.slot]! := by
  have arg := (shape.place j _ pos).1
  have bound : j < actual.size := by rw [prepare_size prepared]; exact (List.getElem?_eq_some_iff.mp arg).1
  apply restore_retained prepared arg (Nat.lt_of_lt_of_le bound keep.1)
  intro plain
  have no : a.window.isNone := by
    cases h : a.window
    · rfl
    · rename_i pair
      obtain ⟨w,g⟩ := pair
      obtain ⟨hit,here,_⟩ := shape.window pos h
      exact (plain _ hit here).elim
  exact held keep pos ⟨no,skipped⟩

private theorem Layout.written {j : Nat} (shape : Layout xs ws plan)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (pos : plan[j]? = some a) (direct : a.writes = true) :
    (restoreParents parents returned)[j]! = returned[j]! := by
  exact restore_plain_value prepared (shape.plain pos (a.writes_plain direct)) returned

/-- The same result must satisfy every occurrence of a repeated actual.
    This is independent of the order used to copy formal slots back. -/
theorem Layout.resultAt {j : Nat} (shape : Layout xs ws plan)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (keep : Holds (demands xs plan) actual returned) (pos : plan[j]? = some a)
    (valid : a.slot < s.size) :
    (restoreArgs (moveArgs s xs) xs (restoreParents parents returned))[a.slot]? =
      some (if a.writes then returned[j]! else s[a.slot]!) := by
  have hit := (shape.place j _ pos).1
  have atSlot : (a.slot,j) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hit
  obtain ⟨k,last⟩ := Analysis.ListCounts.Last.exists_of_mem (List.mem_of_getElem? hit)
  rw [Range.restore_moved,Range.restore_at last valid]
  have other : (a.slot,k) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr last.1
  have equal : (restoreParents parents returned)[k]! = (restoreParents parents returned)[j]! := by
    by_cases eq : k = j
    · rw [eq]
    obtain ⟨b,used,alias⟩ := shape.arg (List.mem_zipIdx_iff_getElem?.mp other)
    have left := shape.unchanged prepared keep used (.inr ⟨_,atSlot,alias.symm,Ne.symm eq⟩)
    have right := shape.unchanged prepared keep pos (.inr ⟨_,other,rfl,eq⟩)
    rw [left,right,alias]
  rw [equal]
  apply congrArg some
  cases writes : a.writes with
  | true => exact shape.written prepared pos writes
  | false => exact shape.unchanged prepared keep pos (.inl writes)

theorem Layout.leave (shape : Layout xs ws plan)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (keep : Holds (demands xs plan) actual returned) :
    leave s returned plan = restoreArgs (moveArgs s xs) xs (restoreParents parents returned) := by
  apply Array.ext (by simp [Transfers.leave,restoreArgs_size,moveArgs_size])
  intro i left right
  have valid : i < s.size := by simpa [Transfers.leave] using left
  have pos := getElem?_pos (restoreArgs (moveArgs s xs) xs (restoreParents parents returned)) i right
  simp only [Transfers.leave,Array.getElem_ofFn]
  cases found : plan.zipIdx.find? (fun (a,_) => a.slot == i && a.writes) with
  | some entry =>
    obtain ⟨a,j⟩ := entry
    have check := List.find?_some found
    change (a.slot == i && a.writes) = true at check
    obtain ⟨eq,write⟩ := Bool.and_eq_true_iff.mp check
    have same : a.slot = i := eq_of_beq eq
    have at_ := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    have result := shape.resultAt prepared keep at_ (same.symm ▸ valid)
    simpa [write,same,pos] using result.symm
  | none =>
    by_cases used : i ∈ xs
    · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp used
      obtain ⟨a,at_,same⟩ := shape.arg hit
      have no := List.find?_eq_none.mp found (a,j) (List.mem_zipIdx_iff_getElem?.mpr at_)
      have copy : a.writes = false := by simpa [same] using no
      have result := shape.resultAt prepared keep at_ (same.symm ▸ valid)
      simpa [copy,same,getElem!_pos s i valid,pos] using result.symm
    · have other := Range.call_other s (restoreParents parents returned) xs i used
      simpa [pos,getElem?_pos s i valid] using other.symm

end Transfers
end Vive.Core.Native
