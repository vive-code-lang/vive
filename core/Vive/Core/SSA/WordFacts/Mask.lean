-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Domain

/-! The six shifts in the known-bit mask fill exactly the positions
    at or below the most significant set bit. -/
namespace Vive.Core.SSA.WordFacts

private def spread (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => let prev := spread x n; prev ||| (prev >>> (2^n))

private theorem spread_at (x n i : Nat) :
    (spread x n).testBit i ↔ ∃ j < 2^n, x.testBit (i+j) := by
  induction n generalizing i with
  | zero =>
    simp [spread]
  | succ n ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,ih,ih,Nat.pow_succ]
    constructor
    · rintro (⟨j,in_,v⟩ | ⟨j,in_,v⟩)
      · exact ⟨j,by omega,v⟩
      · refine ⟨2^n+j,by omega,?_⟩
        rwa [show i+(2^n+j) = 2^n+i+j by omega]
    · rintro ⟨j,in_,v⟩
      by_cases low : j < 2^n
      · exact .inl ⟨j,low,v⟩
      · refine .inr ⟨j-2^n,by omega,?_⟩
        rwa [show 2^n+i+(j-2^n) = i+j by omega]

private theorem spread_eq (x : UInt64) : (through x).toNat = spread x.toNat 6 := by
  simp only [through,UInt64.toNat_or,UInt64.toNat_shiftRight]
  rfl

abbrev bit (v : UInt64) (i : Nat) := v.toNat.testBit i

private theorem far (x : UInt64) (i : Nat) (h : 64 ≤ i) : bit x i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) h))

theorem through_at (x : UInt64) (i : Nat) : bit (through x) i ↔ 2^i ≤ x.toNat := by
  unfold bit
  rw [spread_eq,spread_at]
  constructor
  · rintro ⟨j,_,h⟩
    apply Classical.byContradiction
    intro smaller
    have bound : x.toNat < 2^i := by omega
    have f := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (Nat.le_add_right i j)))
    rw [f] at h
    contradiction
  · intro large
    apply Classical.byContradiction
    intro none_
    have clear : x.toNat >>> i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_shiftRight,Nat.zero_testBit]
      by_cases limit : j < 2^6
      · exact Bool.eq_false_iff.mpr (fun h => none_ ⟨j,limit,h⟩)
      · exact far x _ (by omega)
    rw [Nat.shiftRight_eq_div_pow] at clear
    have := Nat.lt_of_div_eq_zero (Nat.pow_pos (by decide)) clear
    omega

theorem through_covers (le : x ≤ y) (v : bit x i) : bit (through y) i := by
  apply (through_at ..).mpr
  rw [UInt64.le_iff_toNat_le] at le
  apply Classical.byContradiction
  intro h
  have := Nat.testBit_lt_two_pow (show x.toNat < 2^i by omega)
  unfold bit at v
  rw [this] at v
  contradiction

end Vive.Core.SSA.WordFacts
