-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership

/-! Check every ordinal in a typing mask directly on the array. The
    decision returns evidence for the source-ordered list predicate. -/
namespace Vive.Core.Typing

@[specialize] private def test (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0,_ => true
  | k+1,h => p ⟨k,h⟩ && test p k (Nat.le_trans (Nat.le_succ _) h)

private theorem test_ok (p : Fin n → Bool) (h : k ≤ n) :
    test p k h ↔ ∀ i : Fin n, i.val < k → p i := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    rw [test,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨last,earlier⟩ i inside
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp inside) with before | eq
      · exact earlier i before
      · have : (⟨k,h⟩ : Fin n) = i := Fin.ext eq.symm
        rwa [this] at last
    · intro all
      exact ⟨all _ (Nat.lt_succ_self k),fun i hi => all i (Nat.lt_succ_of_lt hi)⟩

private theorem test_all (p : Fin n → Bool) : test p n (Nat.le_refl _) ↔ ∀ i, p i := by
  rw [test_ok]
  exact ⟨fun h i => h i i.isLt,fun h i _ => h i⟩

private theorem zip_iff (a : Array α) (p : α × Nat → Prop) :
    (∀ i : Fin a.size, p (a[i.val], i.val)) ↔ ∀ pair ∈ a.toList.zipIdx, p pair := by
  constructor
  · rintro h ⟨v,i⟩ mem
    rw [List.mk_mem_zipIdx_iff_getElem?,Array.getElem?_toList] at mem
    obtain ⟨valid,atI⟩ := Array.getElem?_eq_some_iff.mp mem
    exact atI ▸ h ⟨i,valid⟩
  · intro h i
    apply h
    simp [List.mk_mem_zipIdx_iff_getElem?]

@[inline] def decideIndexed (a : Array α) (p : α × Nat → Prop) [DecidablePred p] :
    Decidable (∀ item ∈ a.toList.zipIdx, p item) :=
  decidable_of_iff (test (fun i : Fin a.size => decide (p (a[i.val], i.val))) a.size (Nat.le_refl _) = true)
    (by simpa only [test_all,decide_eq_true_eq] using zip_iff a p)

@[inline] def decideRange (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    Decidable (∀ i ∈ List.range n, p i) :=
  decidable_of_iff (test (fun i : Fin n => decide (p i.val)) n (Nat.le_refl _) = true) (by
    rw [test_all]
    simp only [decide_eq_true_eq,List.mem_range]
    exact ⟨fun h i bound => h ⟨i,bound⟩,fun h i => h i.val i.isLt⟩)

/-- Share membership across a traversal, preserving the predicate of the original list. -/
@[inline] def indexedMembers [BEq κ] [Hashable κ] [LawfulBEq κ] (width : Nat) (keys : List κ) :
    {member : κ → Bool // member = keys.contains} := ⟨Analysis.withMembers width keys id, rfl⟩

@[inline] def decideMembers [BEq κ] [LawfulBEq κ] {keys : List κ}
    (has : {member : κ → Bool // member = keys.contains}) : DecidablePred (· ∈ keys) :=
  fun key => decidable_of_iff (has.val key = true) (by rw [has.property,List.contains_iff_mem])

end Vive.Core.Typing
