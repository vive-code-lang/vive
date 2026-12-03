-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Initialization

/-! Intervals of words whose allocation defaults may be omitted.
    An interval remains under observation until a store covers it
    or the owner is discarded. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core.Initialization (ZeroRanges)

abbrev Interval := Nat × Nat

def Includes (r : Interval) (i : Nat) := r.1 ≤ i ∧ i < r.2
instance : Decidable (Includes r i) := inferInstanceAs (Decidable (_ ∧ _))

def Covered (ranges : ZeroRanges) (i : Nat) := ∃ r ∈ ranges, Includes r i

def remove (r cut : Interval) : List Interval :=
  let left := (r.1, min r.2 cut.1)
  let right := (max r.1 cut.2,r.2)
  [left,right].filter (fun x => x.1 < x.2)

theorem remove_iff : Covered (remove r cut) i ↔ Includes r i ∧ ¬ Includes cut i := by
  have keep (r : Interval) (inc : Includes r i) : r.1 < r.2 := Nat.lt_of_le_of_lt inc.1 inc.2
  let a := (r.1,min r.2 cut.1)
  let b := (max r.1 cut.2,r.2)
  have parts : Includes a i ∨ Includes b i ↔ Includes r i ∧ ¬ Includes cut i := by
    simp only [a,b,Includes]; omega
  rw [←parts]
  constructor
  · rintro ⟨x,h,inside⟩
    rcases List.mem_cons.mp (List.mem_filter.mp h).1 with rfl|tail
    · exact .inl inside
    · cases List.mem_singleton.mp tail; exact .inr inside
  · intro h
    rcases h with h|h
    · exact ⟨a,List.mem_filter.mpr ⟨List.mem_cons_self,decide_eq_true (keep _ h)⟩,h⟩
    · exact ⟨b,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,decide_eq_true (keep _ h)⟩,h⟩

def subtract (xs : ZeroRanges) (r : Interval) := xs.flatMap (remove · r)

theorem subtract_iff : Covered (subtract rs r) i ↔ Covered rs i ∧ ¬ Includes r i := by
  constructor
  · rintro ⟨x,hit,inside⟩
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hit
    obtain ⟨yes,no⟩ := remove_iff.mp ⟨x,h,inside⟩
    exact ⟨⟨y,hy,yes⟩,no⟩
  · rintro ⟨⟨q,hit,h⟩,no⟩
    obtain ⟨x,mem,inside⟩ := remove_iff.mpr ⟨h,no⟩
    exact ⟨x,List.mem_flatMap.mpr ⟨q,hit,mem⟩,inside⟩

def omitted (words : Nat) (ranges : ZeroRanges) := ranges.foldl subtract [(0,words)]

theorem omitted_iff : Covered (omitted words ranges) i ↔ i < words ∧ ¬ Covered ranges i := by
  have fold (xs acc : ZeroRanges) : Covered (xs.foldl subtract acc) i ↔ Covered acc i ∧ ¬ Covered xs i := by
    induction xs generalizing acc with
    | nil => simp [Covered]
    | cons r rs ih =>
      simp only [List.foldl_cons,ih,subtract_iff]
      have one : Covered (r::rs) i ↔ Includes r i ∨ Covered rs i := by simp [Covered]
      rw [one,not_or,and_assoc]
  rw [omitted,fold]
  simp [Covered,Includes]

end Vive.Compiler.Optimization.OwnerDefaults
