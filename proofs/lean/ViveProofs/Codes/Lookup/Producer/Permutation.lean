-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Buckets

/-! Distribution and sorting preserve every entry, including
    its multiplicity and numeric tag. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Packing (count index entry place before buckets)

private theorem prepend (bs : List (List Entry)) (x : Entry) (i : Nat) (fit : i < bs.length) :
    (bs.modify i (x :: ·)).flatten.Perm (x :: bs.flatten) := by
  induction bs generalizing i with
  | nil => simp at fit
  | cons head tail ih =>
    cases i with
    | zero => exact .refl _
    | succ j =>
      have ok := (ih j (by simpa using fit)).append_left head
      exact ok.trans List.perm_middle

private theorem gathered (xs : List Item) (bs : Array (List Entry)) (live : m < bs.size) :
    (xs.foldl (place m) bs).toList.flatten.Perm ((xs.map entry).reverse ++ bs.toList.flatten) := by
  induction xs generalizing bs with
  | nil => exact .refl _
  | cons x xs ih =>
    have mem := Nat.lt_of_le_of_lt (index_le x.1 m) live
    rw [List.foldl_cons]
    have fold := ih (place m bs x) (by simpa [place])
    have add : (place m bs x).toList.flatten.Perm (entry x :: bs.toList.flatten) := by
      rw [place,Array.toList_modify]
      exact prepend _ _ _ (by simpa)
    simpa using fold.trans (add.append_left _)

private theorem ordering (bs : List (List Entry)) : (bs.map (List.mergeSort · before)).flatten.Perm bs.flatten := by
  induction bs with
  | nil => exact .refl _
  | cons x xs ih => exact (List.mergeSort_perm x before).append ih

theorem permutation (xs : Array Item) : (groups xs).flatten.Perm (xs.toList.map entry) := by
  let n := count xs.size
  have fit : n-1 < n := by have := count_pos xs.size; omega
  let zero : Array (List Entry) := Array.replicate n []
  have prep := gathered xs.toList zero (m:=n-1) (by simpa [zero])
  have none_ : zero.toList.flatten = [] := by
    simp only [zero,Array.toList_replicate]
    induction n <;> simp_all [List.replicate_succ]
  rw [none_,List.append_nil] at prep
  unfold groups buckets
  simp only [Array.toList_map,←Array.foldl_toList]
  exact (ordering _).trans (prep.trans (List.reverse_perm _))

theorem present (xs : Array Item) : e ∈ (groups xs).flatten ↔ ∃ it ∈ xs.toList, entry it = e := by
  rw [(permutation xs).mem_iff,List.mem_map]

def Shaped (es : List Entry) := ∀ e ∈ es, WellSized e

theorem shaped (xs : Array Item) : Shaped (groups xs).flatten := by
  intro e mem
  obtain ⟨it,_,rfl⟩ := (present xs).mp mem
  exact sized it

end ViveProofs.Codes.Lookup.Producer
