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

private def work (a b : Nat) (xs : Store α) (i : Nat) := xs.swapIfInBounds (a+i) (b+i)
private def walk (rev : Bool) (a b n : Nat) (xs : Store α) :=
  (if rev then (List.range n).reverse else List.range n).foldl (work a b) xs

private theorem length (ls : List Nat) (xs : Store α) : (ls.foldl (work a b) xs).size = xs.size := by
  induction ls generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp [List.foldl_cons,ih,work]

private theorem size (xs : Store α) : (walk rev a b n xs).size = xs.size := length _ xs

private theorem asc (xs : Store α) : walk false a b (n+1) xs = (walk false a b n xs).swapIfInBounds (a+n) (b+n) := by
  simp [walk,List.range_succ,work]

private theorem desc (xs : Store α) : walk true a b (n+1) xs = (walk true (a+1) (b+1) n xs).swapIfInBounds a b := by
  simp only [walk,↓reduceIte,List.range_succ_eq_map,List.reverse_cons,List.foldl_append,List.foldl_cons,
    List.foldl_nil,←List.map_reverse,List.foldl_map]
  have shifted : (fun (s : Store α) i => work a b s i.succ) = work (a+1) (b+1) := by
    funext s i
    unfold work
    rw [show a+i.succ=a+1+i by omega,show b+i.succ=b+1+i by omega]
  rw [shifted]; rfl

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
    dsimp only
    by_cases back : a < b
    · rw [if_pos back]; exact ⟨walk true a b n xs,rfl,size xs,descending xs back dst space⟩
    · rw [if_neg back]; exact ⟨walk false a b n xs,rfl,size xs,ascending xs (by omega) src space⟩
  · contradiction
end Move

end Vive.Core.IndexedBuffer
