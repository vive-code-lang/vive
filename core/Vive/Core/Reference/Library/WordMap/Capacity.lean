-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Placement

/-! The selected backing is the smallest legal bucket count that meets
    the requested usable capacity and the current minimum backing. This
    specification minimizes over all legal layouts. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Capacity

def level : Nat → Nat | 0 => 0 | i+1 => 2^(i+3)
def options := (List.range 62).map level
def largest := 2^63

theorem level_le (i j : Nat) : level i ≤ level j ↔ i ≤ j := by
  cases i with
  | zero => simp [level]
  | succ i =>
    cases j with
    | zero => simp [level,Nat.ne_of_gt (Nat.two_pow_pos _)]
    | succ j => simp only [level,Nat.pow_le_pow_iff_right (show 1 < 2 by decide)]; omega

theorem level_lt (i j : Nat) : level i < level j ↔ i < j := by
  have := level_le j i
  omega

theorem layout (i : Nat) (h : i ≤ 61) : Layout (level i) := by
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    refine .inr ⟨i+3,rfl,?_,?_⟩
    · exact Nat.pow_le_pow_of_le (show 1 < 2 by decide) (show 3 ≤ i+3 by omega)
    · exact Nat.pow_lt_pow_of_lt (show 1 < 2 by decide) (show i+3 < 64 by omega)

theorem index (ok : Layout n) : ∃ i ≤ 61, level i = n := by
  rcases ok with eq | ⟨b,rfl,low,high⟩
  · exact ⟨0,by decide,eq.symm⟩
  · have ge := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (show 2^3 ≤ 2^b from low)
    have lt := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp high
    exact ⟨(b-3)+1,by omega,by rw [level,Nat.sub_add_cancel ge]⟩

theorem legal (n : Nat) : n ∈ options ↔ Layout n := by
  rw [options,List.mem_map]
  constructor
  · rintro ⟨i,h,rfl⟩
    have := List.mem_range.mp h
    exact layout i (by omega)
  · intro ok
    obtain ⟨i,lt,eq⟩ := index ok
    exact ⟨i,List.mem_range.mpr (by omega),eq⟩

theorem top (h : Layout n) : n ≤ largest := by
  obtain ⟨i,lt,rfl⟩ := index h
  exact (level_le i 61).mpr lt

theorem grow (i : Nat) : level (i+1) = max (level i + level i) 8 := by
  cases i with
  | zero => rfl
  | succ i =>
    have le := (level_le 1 (i+1)).mpr (by omega)
    change 8 ≤ level (i+1) at le
    rw [Nat.max_eq_left (by omega)]
    change 2^((i+3)+1) = 2^(i+3) + 2^(i+3)
    rw [Nat.pow_succ]
    omega

def Offers (base need n : Nat) := Layout n ∧ base ≤ n ∧ need ≤ room n

private def choices (base need : Nat) :=
  options.filter (fun n => decide (base ≤ n ∧ need ≤ room n))

private theorem accepts (base need n : Nat) : n ∈ choices base need ↔ Offers base need n := by
  simp only [choices,List.mem_filter,legal,decide_eq_true_eq,Offers]

def choose (base need : Nat) := (choices base need).min?

theorem selected (base need n : Nat) :
    choose base need = some n ↔ Offers base need n ∧ ∀ c, Offers base need c → n ≤ c := by
  simp only [choose,List.min?_eq_some_iff',accepts]

theorem unavailable (base need : Nat) : choose base need = none ↔ ∀ c, ¬Offers base need c := by
  simp only [choose,List.min?_eq_none_iff,←accepts]
  cases choices base need with
  | nil => simp
  | cons a xs => simp; exact ⟨a,fun ne => (ne rfl).elim⟩

theorem sufficient (ok : Layout base) (le : need ≤ room base) : choose base need = some base :=
  (selected ..).mpr ⟨⟨ok,Nat.le_refl _,le⟩,fun _ e => e.2.1⟩

theorem advance (small : room (level i) < need) :
    choose (level i) need = choose (level (i+1)) need := by
  have offers (c : Nat) : Offers (level i) need c ↔ Offers (level (i+1)) need c := by
    constructor
    · rintro ⟨lay,base,fits⟩
      refine ⟨lay,?_,fits⟩
      obtain ⟨j,_,rfl⟩ := index lay
      have ge := (level_le ..).mp base
      apply (level_le ..).mpr
      by_cases eq : i = j
      · subst i; omega
      · omega
    · rintro ⟨lay,base,fits⟩
      exact ⟨lay,Nat.le_trans ((level_le ..).mpr (by omega)) base,fits⟩
  apply Option.ext
  intro n
  change choose _ _ = some n ↔ choose _ _ = some n
  simp only [selected,offers]

theorem exhausted (small : room largest < need) : choose base need = none := by
  apply (unavailable ..).mpr
  rintro c ⟨h,_,le⟩
  have bound := top h
  unfold room at *
  omega

end Capacity

end Vive.Core.Reference.Library.WordMap
