-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.CallIndex

/-! Relate the indexed call write set to the declared formal positions. -/
namespace Vive.Core.InputPlan

private theorem array_marks (keep : List Nat) (mask : Array Bool) (i : Nat) (hit : i < mask.size) :
    ((keep.foldl (fun b k => b.setIfInBounds k true) mask)[i]?.getD false) =
      (mask[i]?.getD false || keep.contains i) := by
  induction keep generalizing mask with
  | nil => simp
  | cons j tail ih =>
    rw [List.foldl_cons,ih _ (by simpa using hit),Array.getElem?_setIfInBounds]
    by_cases eq : j = i
    · simp [eq,hit]
    · simp [eq,Ne.symm eq]

private theorem word_marks (keep : List Nat) (mask : UInt64) (i n : Nat) (hit : i < n) (small : n ≤ 64) :
    BitMask.wordContains
      (keep.foldl (fun b k => if k < n then b ||| BitMask.wordBit k else b) mask) i =
      (BitMask.wordContains mask i || keep.contains i) := by
  induction keep generalizing mask with
  | nil => simp
  | cons j tail ih =>
    rw [List.foldl_cons,ih]
    by_cases valid : j < n
    · have word : i < 64 := by omega
      have other : j < 64 := by omega
      simp only [if_pos valid,BitMask.wordContains_nat _ word,UInt64.toNat_or,
        BitMask.wordBit_nat other,Nat.testBit_or]
      by_cases eq : j = i
      · simp [eq]
      · simp [eq,Ne.symm eq]
    · simp [valid,show i ≠ j by omega]

private theorem filter_map_eq (xs : List α) (f g : α → Option β)
    (same : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    rw [List.filterMap_cons,List.filterMap_cons,same x (by simp), ih (fun y h => same y (by simp [h]))]

/-- Both mask representations preserve the order and multiplicity of actuals. -/
theorem writes_eq (plan : InputPlan) (name : String) (args : List Nat) :
    plan.writes name args = args.zipIdx.filterMap fun (slot,i) =>
      if (plan.getD name []).contains i then none else some slot := by
  unfold writes
  generalize plan.getD name [] = kept
  match kept with
  | [] => simp [List.filterMap_eq_map',List.zipIdx_map_fst]
  | [j] =>
    apply filter_map_eq
    rintro ⟨v,i⟩ _
    simp
  | j :: k :: rest =>
    dsimp only
    split
    · rename_i small
      apply filter_map_eq
      rintro ⟨v,i⟩ member
      obtain ⟨hit,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)
      dsimp only at hit ⊢
      rw [word_marks _ _ _ _ hit small,BitMask.wordContains_nat _ (by omega : i < 64)]
      simp
    · apply filter_map_eq
      rintro ⟨v,i⟩ member
      obtain ⟨hit,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)
      dsimp only at hit ⊢
      rw [array_marks _ _ _ (by simpa using hit)]
      simp [hit]

theorem mem_writes {inputs : InputPlan} {args : List Nat} :
    i ∈ inputs.writes name args ↔ ∃ j, (i,j) ∈ args.zipIdx ∧ j ∉ inputs.getD name [] := by
  rw [writes_eq,List.mem_filterMap]
  simp [List.contains_iff_mem]
  constructor
  · rintro ⟨_,j,pair,miss,rfl⟩; exact ⟨j,pair,miss⟩
  · rintro ⟨j,pair,miss⟩; exact ⟨_,j,pair,miss,rfl⟩

theorem outside {inputs : InputPlan} {args : List Nat} (notWritten : i ∉ inputs.writes name args)
    (pair : (i,j) ∈ args.zipIdx) : j ∈ inputs.getD name [] := by
  simp [mem_writes] at notWritten
  exact notWritten j pair

end Vive.Core.InputPlan
