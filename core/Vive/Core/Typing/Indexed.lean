-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Check every ordinal in a typing mask directly on the array. The
    decision returns evidence for the source-ordered list predicate. -/
namespace Vive.Core.Typing

@[specialize] private def test (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0,_ => true
  | k+1,h => p ⟨k,h⟩ && test p k (by omega)

private theorem test_all (p : Fin n → Bool) : test p n (Nat.le_refl _) ↔ ∀ i, p i := by
  have eq (k : Nat) (h : k ≤ n) : test p k h = k.all fun i hi => p ⟨i,by omega⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [test, Nat.all, ih, Bool.and_comm]
  rw [eq, Nat.all_eq_finRange_all, List.all_eq_true]
  simp [List.finRange,List.mem_ofFn]

@[inline] def decideIndexed (a : Array α) (p : α × Nat → Prop) [DecidablePred p] :
    Decidable (∀ item ∈ a.toList.zipIdx, p item) :=
  decidable_of_iff (test (fun i : Fin a.size => decide (p (a[i.val],i.val))) a.size (Nat.le_refl _)) (by
    simp [test_all,Fin.forall_iff,Prod.forall,List.mk_mem_zipIdx_iff_getElem?,Array.getElem?_eq_some_iff]
    exact ⟨fun h x i hi eq => eq ▸ h i hi,fun h i hi => h _ i hi rfl⟩)

@[inline] def decideRange (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    Decidable (∀ i ∈ List.range n, p i) :=
  decidable_of_iff (test (fun i : Fin n => decide (p i.val)) n (Nat.le_refl _))
    (by simp [test_all,Fin.forall_iff])

end Vive.Core.Typing
