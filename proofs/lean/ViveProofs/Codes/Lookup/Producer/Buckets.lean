-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Hash
import ViveProofs.Codes.Lookup.Producer.Order

/-! Each table bucket contains precisely the entries hashing
    to its index, ordered by length and then packed words. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Packing (count index entry place before buckets)

def mask (xs : Array Item) := count xs.size - 1

def groups (xs : Array Item) := (buckets xs).toList

def selected (m i : Nat) (items : List Item) := (items.filter (fun it => index m it.1 == i)).map entry

theorem placed (m : Nat) (xs : List Item) (bs : Array (List Entry)) : (xs.foldl (place m) bs).size = bs.size := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih]; simp [place]

private theorem found (m : Nat) (xs : List Item) (bs : Array (List Entry)) (i : Nat) :
    (xs.foldl (place m) bs)[i]? = bs[i]?.map ((selected m i xs).reverse ++ ·) := by
  induction xs generalizing bs with
  | nil => simp [selected]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,place,Array.getElem?_modify]
    by_cases eq : index m x.1 = i
    · simp [selected,eq,Function.comp_def]
    · simp [selected,eq,Ne.symm eq]

theorem size (xs : Array Item) : (groups xs).length = count xs.size := by
  simp [groups,buckets,←Array.foldl_toList,placed]

def sorted (xs : Array Item) (i : Nat) := (selected (mask xs) i xs.toList).reverse.mergeSort before

theorem at_group (xs : Array Item) (i : Nat) (live : i < count xs.size) :
    (groups xs)[i]? = some (sorted xs i) := by
  simp [groups,buckets,←Array.foldl_toList,found,live,sorted,mask]

theorem selected_iff : e ∈ sorted xs i ↔ ∃ item ∈ xs.toList, index (mask xs) item.1 = i ∧ entry item = e := by
  unfold sorted
  rw [(List.mergeSort_perm ..).mem_iff,List.mem_reverse]
  simp [selected,and_assoc]

theorem stored (xs : Array Item) (it : Item) (mem : it ∈ xs.toList) :
    entry it ∈ sorted xs (index (mask xs) it.1) := selected_iff.mpr ⟨it,mem,rfl,rfl⟩

theorem sorted_order : (sorted xs i).Pairwise (fun a b => before a b) := ordered _

end ViveProofs.Codes.Lookup.Producer
