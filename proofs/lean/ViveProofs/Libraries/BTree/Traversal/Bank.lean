-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

theorem restore_four {out : Slots} {args : List Nat} {i j k l n : Nat} {s : Bank} {v w x y : Option Value}
    (received : gatherArgs (packed n ((((Bank.set s i v).set j w).set k x).set l y)) args = out)
    (a : i ∈ args := by simp) (b : j ∈ args := by simp) (c : k ∈ args := by simp)
    (d : l ∈ args := by simp) :
    Restoration (packed n s) args out (packed n ((((Bank.set s i v).set j w).set k x).set l y)) :=
  restore_bank received fun p miss => by
    simp only [Bank.set_away a miss,Bank.set_away b miss,Bank.set_away c miss,
      Bank.set_away d miss]

theorem initialSlots (xs : Slots) (s : Bank) (pre : xs = packed n s)
    (vacant : ∀ i, n ≤ i → s i = none) (count : Nat) : xs ++ Array.replicate count none = packed (n+count) s := by
  subst xs
  apply Array.ext
  · simp
  intro i a b
  rw [packed_index]
  by_cases low : i < n
  · rw [Array.getElem_append_left (show i < (packed n s).size by simpa using low),packed_index]
  · rw [Array.getElem_append_right (show (packed n s).size ≤ i by simpa using Nat.le_of_not_gt low)]
    simp [vacant i (by omega)]

theorem onlyInput {xs : Slots} {x : Value} (pos : 0 < n)
    (pre : xs = packed n (Bank.empty.set 0 (some x))) (count : Nat) :
    xs ++ Array.replicate count none = packed (n+count) (Bank.empty.set 0 (some x)) := by
  refine initialSlots xs _ pre ?_ count
  intro i low
  simp [Bank.set,Bank.empty,show 0 ≠ i by omega]

end Traversal

end ViveProofs.Libraries.BTree
