-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs

/-! Relate the native input mask and the indexed call writes to the
    declared formal positions. -/
namespace Vive.Core.InputPlan

theorem get_more (t : InputPlan) (items : List Nat) :
    (t.more (k,items)).getD n [] = (if k = n then items else []) ++ t.getD n [] := by
  cases items
  · simp [InputPlan.more]
  by_cases eq : k = n <;> simp [InputPlan.more,eq,Std.HashMap.getD_insert]

/-- A body input outside the provider and shared-reference masks must come
    from a descriptor or scalar certificate. Only this name and slot matter. -/
theorem body_input (hit : i ∈ (analyze p).getD n [])
    (body : ∀ q ∈ p.procs, q.decl.name = n → q.decl.nativeLeaf = none ∧
      ∀ s, q.decl.args[i]? = some s → s.sharedReferenceInput = false) :
    i ∈ (ByteInputs.index (ByteInputs.build p)).getD n [] ∨
      (n,i) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p) := by
  let good := fun (t : InputPlan) => i ∈ t.getD n [] →
    i ∈ (ByteInputs.index (ByteInputs.build p)).getD n [] ∨
      (n,i) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p)
  have base : good (ByteInputs.index (ByteInputs.build p)) := Or.inl
  have kept : good ((ScalarInputs.buildPlan p).foldl more (ByteInputs.index (ByteInputs.build p))) := by
    apply List.foldlRecOn _ _ base
    rintro t prior ⟨k,slots⟩ row member
    rw [get_more] at member
    rcases List.mem_append.mp member with new | old
    · split at new <;> try contradiction
      subst k
      exact .inr (List.mem_flatMap.mpr ⟨(n,slots),row,List.mem_map.mpr ⟨i,new,rfl⟩⟩)
    · exact prior old
  have all : good (analyze p) := by
    apply List.foldlRecOn _ _ kept
    intro t prior q member found
    apply prior
    by_cases same : q.decl.name = n
    · obtain ⟨local_,ordinary⟩ := body q member same
      simp only [boundary,local_,get_more,same,if_true,List.mem_append] at found
      rcases found with ref | old
      · obtain ⟨⟨s,j⟩,pair,hit⟩ := List.mem_filterMap.mp ref
        simp at hit
        obtain ⟨shared,rfl⟩ := hit
        rw [ordinary s (List.mk_mem_zipIdx_iff_getElem?.mp pair)] at shared
        contradiction
      · exact old
    · unfold boundary at found
      split at found <;> simpa [Std.HashMap.getD_insert,get_more,same,Ne.symm same] using found
  exact all hit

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
