-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWord.Frame.Model

/-! Read individual bounds after a persistent update or merge. -/
namespace Vive.Core.StoredWord.Frame

def joinValue (a b : Nat) := if a == 0 || b == 0 then 0 else max a b

private theorem slot_join (a b : Nat) : slot (fun _ => none) a b = joinValue a b := by
  simp only [slot,edit,joinValue,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,ite_self]
  repeat' split
  all_goals simp only [Option.getD_some,Option.getD_none]; omega

private theorem get_singleton (n i code j : Nat) :
    (singleton n i code).get? j =
      if j < n then some (if i = j then code else 0) else none := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    rw [singleton]
    split
    · simp only [get?]
      by_cases point : i = j
      · subst j; simp [Array.getElem?_setIfInBounds_self]
      · simp [Array.getElem?_setIfInBounds_ne point,Array.getElem?_replicate,point]
    · split <;> simp only [get?]
      all_goals split
      · rw [ih (n/2) (by omega)]
        simp_all; omega
      · simp only [show i ≠ j by omega,if_false,show (j-n/2 < n-n/2) ↔ j<n by omega]
      · simp [show i ≠ j by omega,show j < n by omega]
      · rw [ih (n-n/2) (by omega)]
        have under : (j - n/2 < n-n/2) = (j < n) := propext (by omega)
        have eq : (i - n/2 = j-n/2) = (i = j) := propext (by omega)
        simp only [eq,under]

@[simp] private theorem get_block (xs : Array Nat) (i : Nat) : (block xs).get? i = xs[i]? := by
  unfold block
  split
  · rename_i all
    by_cases h : i < xs.size
    · have eq := Array.all_eq_true.mp all i h
      simp [get?,h,beq_iff_eq.mp eq]
    · simp [get?,h,getElem?_neg xs i h]
  · rfl

@[simp] private theorem get_branch (n : Nat) (a b : Frame) (i : Nat) :
    (branch n a b).get? i = if i < n/2 then a.get? i else b.get? (i-n/2) := by
  cases a <;> cases b <;> try rfl
  simp only [branch]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp only [get?]
    by_cases first : i < n/2
    · simp [first,show i < n by omega]
    · simp [first,show (i-n/2 < n-n/2) ↔ i<n by omega]
  · rfl

theorem get_put (f : Frame) (i j code : Nat) :
    (f.put i code).get? j = (f.get? j).map fun old => if i = j then code else old := by
  induction f generalizing i j with
  | unknown n =>
    by_cases z : code = 0
    · by_cases h : j < n <;> simp [put,get?,z,h]
    by_cases hi : n ≤ i
    · by_cases hj : j < n
      · simp [put,get?,hi,hj,show i ≠ j by omega]
      · simp [put,get?,hi,hj]
    · by_cases h : j < n <;> simp [put,get?,get_singleton,z,hi,h]
  | leaf xs =>
    have update : (xs.setIfInBounds i code)[j]? = (xs[j]?).map (fun old => if i = j then code else old) := by
      by_cases point : i = j
      · subst j
        rw [Array.getElem?_setIfInBounds_self]
        by_cases hit : i < xs.size
        · simp [hit]
        · simp [hit,getElem?_neg xs i hit]
      · simp [point]
    simp only [put,get?]
    split
    · by_cases eq : i = j <;> simp_all [get?]
    · split <;> simpa [get?] using update
  | split n a b la rb =>
    by_cases hi : i < n/2 <;> by_cases hj : j < n/2
    · simp [put,get?,hi,hj,la]
    · simp [put,get?,hi,hj,show i ≠ j by omega]
    · simp [put,get?,hi,hj,show i ≠ j by omega]
    · simp [put,get?,hi,hj,rb,show (i-n/2 = j-n/2) ↔ i = j by omega]

/-- A nonzero bound at a merge comes from both incoming paths. -/
theorem get_join (a b : Frame) (i code : Nat) (hit : (a.join b).get? i = some code)
    (narrow : code ≠ 0) : ∃ x y, a.get? i = some x ∧ b.get? i = some y ∧ joinValue x y = code := by
  induction a generalizing b i with
  | unknown n =>
    rw [join, merge.eq_def] at hit
    split at hit <;> simp [get?,size] at hit <;> omega
  | leaf xs =>
    rw [join, merge.eq_def] at hit
    split at hit
    · rename_i h
      rw [←beq_iff_eq.mp h]
      exact ⟨code,code,hit,hit,by simp [joinValue,narrow]⟩
    · cases b with
      | leaf ys =>
        simp only [get_block,get?,Array.getElem?_zipWith] at hit
        cases l : xs[i]? <;> cases r : ys[i]? <;> simp [l,r] at hit
        exact ⟨_,_,l,r,by rwa [slot_join] at hit⟩
      | unknown | split => simp [get?] at hit; omega
  | split n x y l r =>
    rw [join, merge.eq_def] at hit
    split at hit
    · rename_i h
      rw [←beq_iff_eq.mp h]
      exact ⟨code,code,hit,hit,by simp [joinValue,narrow]⟩
    · cases b with
      | split m z w =>
        simp only at hit
        split at hit
        · rename_i h
          have eq := beq_iff_eq.mp h
          subst m
          by_cases first : i < n/2
          · simp only [get_branch,get?,if_pos first] at hit ⊢
            exact l z i hit
          · simp only [get_branch,get?,if_neg first] at hit ⊢
            exact r w (i - n/2) hit
        · simp [get?] at hit; omega
      | unknown | leaf => simp [get?] at hit; omega

end Vive.Core.StoredWord.Frame
