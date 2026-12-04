-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

theorem initialSlots (xs : Slots) (s : Bank) (pre : xs = packed n s)
    (vacant : ∀ i, n ≤ i → s i = none) (count : Nat) : xs ++ Array.replicate count none = packed (n+count) s := by
  subst xs
  apply Array.ext
  · simp
  intro i a b
  rw [Keys.packed_index]
  by_cases low : i < n
  · rw [Array.getElem_append_left (show i < (packed n s).size by simpa using low),Keys.packed_index]
  · rw [Array.getElem_append_right (show (packed n s).size ≤ i by simpa using Nat.le_of_not_gt low)]
    simp [vacant i (by omega)]

end Traversal

end ViveProofs.Libraries.BTree
