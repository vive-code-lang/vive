-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer
import Vive.Core.IndexedBuffer.Move.Model

/-! The value of every slot after moveWithin, including overlapping
    ranges. The proof follows the ordered swaps of the actual primitive. -/
namespace Vive.Core.IndexedBuffer

namespace Move
abbrev Store (α : Type) := Array (Option α)
def read (xs : Store α) (k : Nat) := xs[k]!

private theorem exchanged (xs : Store α) (hi : i < xs.size) (hj : j < xs.size) :
    read (xs.swapIfInBounds i j) = swap (read xs) i j := by
  funext k
  unfold read swap
  by_cases h : k < xs.size
  · have hs : k < (xs.swap i j hi hj).size := by simpa
    simp only [Array.swapIfInBounds,dif_pos hi,dif_pos hj,getElem!_pos (xs.swap i j hi hj) k hs,Array.getElem_swap,
      getElem!_pos xs i hi,getElem!_pos xs j hj,getElem!_pos xs k h]
  · have hs : ¬k < (xs.swapIfInBounds i j).size := by simpa using h
    simp only [getElem!_neg (xs.swapIfInBounds i j) k hs,getElem!_neg xs k h,if_neg (show k ≠ i by omega),if_neg (show k ≠ j by omega)]

private theorem size (xs : Store α) : (walk rev a b n xs).size = xs.size :=
  (walk_perm rev a b n xs).length_eq

private theorem asc (xs : Store α) : walk false a b (n+1) xs = (walk false a b n xs).swapIfInBounds (a+n) (b+n) := by
  induction n generalizing a b xs with
  | zero => rfl
  | succ n ih =>
    rw [walk,if_neg Bool.false_ne_true,ih]
    simp [walk,Nat.add_assoc,Nat.add_comm 1]

private theorem desc (xs : Store α) : walk true a b (n+1) xs = (walk true (a+1) (b+1) n xs).swapIfInBounds a b := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [walk,if_pos rfl,ih]
    simp [walk,Nat.add_assoc,Nat.add_comm 1]

private theorem ascending (xs : Store α) (lt : b ≤ a) (span : a+n ≤ xs.size) (space : vacant (read xs) a b n) :
    read (walk false a b n xs) = effect (read xs) a b n := by
  induction n with
  | zero => exact funext fun i => (zero ..).symm
  | succ n ih =>
    have h := ih (by omega) (lower lt space)
    rw [asc,exchanged _ (by rw [size]; omega) (by rw [size]; omega),h]
    exact funext (forward _ lt space)

private theorem descending (xs : Store α) (lt : a < b) (span : b+n ≤ xs.size) (space : vacant (read xs) a b n) :
    read (walk true a b n xs) = effect (read xs) a b n := by
  induction n generalizing a b with
  | zero => exact funext fun i => (zero ..).symm
  | succ n ih =>
    have h := ih (show a+1 < b+1 by omega) (by omega) (higher (by omega) space)
    rw [desc,exchanged _ (by rw [size]; omega) (by rw [size]; omega),h]
    exact funext (backward _ lt space)

theorem exact_move (xs : Store α) (src : a+n ≤ xs.size) (dst : b+n ≤ xs.size)
    (live : ∀ i, inside a n i → (read xs i).isSome) (space : vacant (read xs) a b n) :
    ∃ ys, moveWithin xs a (a+n) b = some ys ∧ ys.size = xs.size ∧ read ys = effect (read xs) a b n := by
  have ok : (moveWithin xs a (a+n) b).isSome := by
    refine moveWithin_admitted (by omega) (fun i lt => live _ (by unfold inside; omega)) ?_
    intro i lt
    by_cases overlap : inside a n (b+i)
    · exact Or.inl overlap
    · have hole := space _ (show inside b n (b+i) by unfold inside; omega) overlap
      right; change (read xs (b+i)).isNone; rw [hole]; rfl
  unfold moveWithin at ok ⊢
  split at ok
  · rename_i h
    rw [if_pos h,show a+n-a=n by omega]
    by_cases back : a < b
    · rw [decide_eq_true back]; exact ⟨walk true a b n xs,rfl,size xs,descending xs back dst space⟩
    · rw [decide_eq_false back]; exact ⟨walk false a b n xs,rfl,size xs,ascending xs (by omega) src space⟩
  · contradiction
end Move

end Vive.Core.IndexedBuffer
