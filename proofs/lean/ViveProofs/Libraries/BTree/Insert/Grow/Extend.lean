-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Arena

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference IndexedBuffer
open Resident.Stable (Indices)

theorem keep (xs : Array α) (small : n ≤ xs.size) : extend xs n d=xs := by
  rw [extend,Nat.sub_eq_zero_of_le small,Array.replicate_zero,Array.append_empty]

theorem size (xs : Array α) (n : Nat) (d : α) : (extend xs n d).size=max xs.size n := by
  simp only [extend,Array.size_append,Array.size_replicate]
  omega

theorem first (xs : Array α) (live : i < xs.size) : (extend xs n d)[i]?=xs[i]? := by
  rw [extend,Array.getElem?_append_left live]

theorem get (xs : Array α) (n i : Nat) (d : α) : (extend xs n d)[i]?.getD d = xs[i]?.getD d := by
  by_cases low : i < xs.size
  · rw [first _ low]
  rw [Array.getElem?_eq_none (by omega : xs.size ≤ i),extend,Array.getElem?_append_right (by omega)]
  by_cases inside : i-xs.size < n-xs.size <;> simp [inside]

def words (t : Indices) (n : Nat) := { t with table:=extend t.table n 0 }

@[simp] theorem count (t : Indices) (n : Nat) : (words t n).size=max t.size n := size _ _ _

@[simp] theorem same (t : Indices) (n i : Nat) : (words t n).map i=t.map i :=
  congrArg UInt64.toNat (get _ _ _ _)

theorem sameCell (xs : Array (Option α)) (n i : Nat) : (extend xs n none)[i]?.join=xs[i]?.join := by
  have field (v : Option (Option α)) : v.join=v.getD none := by cases v <;>rfl
  rw [field,field,get]

def store (v : Store) (n : Nat) (width : n < UInt64.size) : Store :=
  { v with
    cells := extend v.cells n none
    width := by rw [size];have := v.width;omega
    length := by rw [size];have := v.length;omega
    resident := fun i low => (first _ (v.inside low)).trans (v.resident i low)
    complete := by
      intro j live
      rw [sameCell] at live
      exact v.complete j live }

end ViveProofs.Libraries.BTree.Insert.Grow
