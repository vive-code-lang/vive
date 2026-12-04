-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveCodeLookup
import ViveProofs.Codes.Lookup.Image

/-! A producer entry retains the exact length, ordinal and
    overlapping big-endian words read by the checked lookup. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

private theorem fold (xs : Array α) (f : β → α → β) (base : β) (i j : Nat) :
    xs.foldl f base i j = (xs.toList.extract i j).foldl f base := by
  have e := Array.foldlM_start_stop (m:=Id) (f:=fun x y => f x y) (xs:=xs) (b:=base) (start:=i) (stop:=j)
  change xs.foldl f base i j = (xs.extract i j).foldl f base at e
  rw [e,←Array.foldl_toList,Array.toList_extract]

private theorem subword (xs : List UInt8) (i : Nat) :
    xs.extract i (min (i+8) xs.length) = (xs.drop i).take 8 := by
  unfold List.extract
  by_cases h : i+8 ≤ xs.length
  · simp [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right (by omega)]
    rw [List.take_of_length_le (l:=xs.drop i) (by simp),List.take_of_length_le (by simp; omega)]

theorem block_eq (xs : Array UInt8) (k : Nat) : Packing.block xs k = word (block xs.toList k) := by
  unfold Packing.block
  dsimp only
  rw [fold,←Array.length_toList,subword]
  rfl

theorem words (x : Item) : (Packing.entry x).words = pieces x.1.toList := by
  unfold Packing.entry
  dsimp only
  apply List.ext_getElem?
  intro k
  by_cases live : k < (x.1.size+7)/8
  · rw [at_block _ (by simpa using live)]
    simp [live,block_eq]
  · have stop : (pieces x.1.toList).length ≤ k := by simpa [pieces_length] using Nat.le_of_not_gt live
    rw [List.getElem?_eq_none stop,List.getElem?_eq_none (by simp; omega)]

def WellSized (e : Entry) := e.words.length = (e.size+7)/8

theorem sized (x : Item) : WellSized (Packing.entry x) := by simp [WellSized,Packing.entry]

theorem key_iff (x y : Item) : (Packing.entry x).key = (Packing.entry y).key ↔ x.1 = y.1 := by
  rw [Entry.key,Entry.key,Prod.mk.injEq,words,words]
  change x.1.size = y.1.size ∧ pieces x.1.toList = pieces y.1.toList ↔ _
  constructor
  · rintro ⟨size,eq⟩
    exact Array.toList_inj.mp ((pieces_iff (by simpa using size)).mp eq)
  · intro eq; rw [eq]; exact ⟨rfl,rfl⟩

end ViveProofs.Codes.Lookup.Producer
