-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Compare

/-! The longest spelling and the two boundaries consulted by the
    worker include the entire bucket of any nonempty source label. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)

def maximum (f : α → Nat) (xs : List α) (base := 0) := xs.foldl (fun n x => max n (f x)) base

theorem maximum_le (f : α → Nat) (xs : List α) (n b : Nat) :
    maximum f xs n ≤ b ↔ n ≤ b ∧ ∀ x ∈ xs, f x ≤ b := by
  induction xs generalizing n with
  | nil => simp [maximum]
  | cons x xs ih =>
    change maximum f xs (max n (f x)) ≤ b ↔ _
    simp [ih,show max n (f x) ≤ b ↔ n ≤ b ∧ f x ≤ b by omega,and_assoc]

theorem le_maximum {xs : List α} (f : α → Nat) (mem : x ∈ xs) : f x ≤ maximum f xs :=
  ((maximum_le f xs 0 _).mp (Nat.le_refl _)).2 x mem

theorem longest (fit : Fits bs) (ok : Shaped bs.flatten) :
    (view m bs).longest.toNat = maximum Entry.size bs.flatten := by
  have bound : maximum Entry.size bs.flatten ≤ 2^64-1 :=
    (maximum_le _ _ _ _).mpr ⟨by decide,fun _ h => by have := fit.item ok h; omega⟩
  change (maximum _ _) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem base_lt (fit : Fits bs) (i : Nat) : base bs i < 2^64 := by
  have tags := fit.tags
  apply Nat.lt_of_le_of_lt _ tags
  simpa [base,List.flatMap] using start_le id bs i

theorem bucket_eq (fit : Fits bs) (ok : Shaped bs.flatten) (h : Packing.entry it ∈ bs.flatten)
    (nonempty : 0 < it.1.size) (idx : Packing.index m it.1 = i) (live : i < bs.length) :
    bucket (view m bs) it.1.toList = some (base bs i,base bs (i+1)) := by
  have len : it.1.size ≤ (view m bs).longest.toNat := by
    rw [longest fit ok]
    exact le_maximum Entry.size h
  have hv : (hash (view m bs).mask it.1.toList).toNat = i := (index_eq ..).symm.trans idx
  have next : (hash (view m bs).mask it.1.toList+1).toNat = i+1 := by
    rw [UInt64.toNat_add,hv]
    have := fit.count
    exact Nat.mod_eq_of_lt (by change i+1 < 2^64; omega)
  have left := boundary (m:=m) (bs:=bs) (i:=i) (by omega)
  have right := boundary (m:=m) (bs:=bs) (i:=i+1) (by omega)
  unfold bucket
  simp only [Array.length_toList,nonempty,len,decide_true,Bool.true_and,hv,next,left,right]
  change some ((base bs i)%2^64,(base bs (i+1))%2^64) = _
  rw [Nat.mod_eq_of_lt (base_lt fit i),Nat.mod_eq_of_lt (base_lt fit (i+1))]

end ViveProofs.Codes.Lookup.Producer
