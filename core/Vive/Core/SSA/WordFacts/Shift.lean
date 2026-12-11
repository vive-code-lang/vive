-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Arithmetic

/-! Bounds for masked shifts and the two successful divmod results. -/
namespace Vive.Core.SSA.WordFacts
variable {x y : UInt64} {a b : Known}

private theorem right (x y : UInt64) (h : y < 64) :
    (x >>> y).toNat = x.toNat / 2^y.toNat := by
  rw [UInt64.toNat_shiftRight,Nat.mod_eq_of_lt (show y.toNat < 64 from h),Nat.shiftRight_eq_div_pow]

private theorem left (x y : UInt64) (h : y < 64) (ok : x.toNat * 2^y.toNat < 2^64) :
    (x <<< y).toNat = x.toNat * 2^y.toNat := by
  rw [UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt (show y.toNat < 64 from h),Nat.shiftLeft_eq,Nat.mod_eq_of_lt ok]

private theorem masked {k : UInt64} (h : k < 64) : k % 64 = k :=
  UInt64.toNat_inj.mp ((UInt64.toNat_mod k 64).trans (Nat.mod_eq_of_lt h))

private theorem divided {n m p q : Nat} (h : n ≤ m) (le : p ≤ q) (pos : 0 < p) :
    n / q ≤ m / p :=
  Nat.le_trans (Nat.div_le_div_left le pos) (WordProducts.div_mono h)

theorem shifted_right (p : Matches a x) (q : Matches b y) (ok : b.high < 64) :
    Matches (interval (a.low >>> b.high) (a.high >>> b.low)) (IR.Bin.eval .shr x y) := by
  have mid : y < 64 := Nat.lt_of_le_of_lt q.upper ok
  have lo : b.low < 64 := Nat.lt_of_le_of_lt q.lower mid
  rw [IR.Bin.eval,masked mid]
  apply within
  · rw [UInt64.le_iff_toNat_le,right _ _ ok,right _ _ mid]
    exact divided p.lower (Nat.pow_le_pow_right (by decide) q.upper) (Nat.pow_pos (by decide))
  · rw [UInt64.le_iff_toNat_le,right _ _ mid,right _ _ lo]
    exact divided p.upper (Nat.pow_le_pow_right (by decide) q.lower) (Nat.pow_pos (by decide))

/-- This predicate works for any mask covering the significant bits of
    the shifted word. A nonzero shift also needs the lower bound. -/
theorem window_zero {count mask : UInt64} (observed : Matches a x) (ok : a.preservesZero count mask) :
    IR.Bin.eval .band (IR.Bin.eval .shr x count) mask = 0 ↔ x = 0 := by
  let s := count % 64
  let v := x >>> s
  change v &&& mask = 0 ↔ x = 0
  have monotone {u w : UInt64} (h : u ≤ w) : u >>> s ≤ w >>> s := by
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact WordProducts.div_mono h
  simp only [Known.preservesZero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at ok
  have keep : v &&& mask = v := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    change bit (v &&& mask) i = bit v i
    rw [bit_and]
    cases h : bit v i
    · simp
    · have cover := through_covers (monotone observed.upper) h
      have m := congrArg (fun w : UInt64 => bit w i) ok.2
      simpa only [s, bit_and,cover,Bool.true_and] using m
  rw [keep]
  rcases ok.1 with zero | positive
  · simp [v, s,zero]
  · constructor
    · intro empty
      have lower := monotone observed.lower
      change a.low >>> s ≤ v at lower
      rw [empty] at lower
      exact False.elim (positive (UInt64.le_antisymm lower UInt64.zero_le))
    · intro empty
      simp [v,empty]

theorem shifted_left (p : Matches a x) (q : Matches b y) (ok : b.high < 64) (nowrap : a.high ≤ largest >>> b.high) :
    Matches (interval (a.low <<< b.low) (a.high <<< b.high)) (IR.Bin.eval .shl x y) := by
  have mid : y < 64 := Nat.lt_of_le_of_lt q.upper ok
  have lo : b.low < 64 := Nat.lt_of_le_of_lt q.lower mid
  have high : a.high.toNat * 2^b.high.toNat < 2^64 := by
    rw [UInt64.le_iff_toNat_le,right _ _ ok,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))] at nowrap
    exact Nat.lt_of_le_of_lt nowrap largest.toNat_lt
  have above : x.toNat*2^y.toNat ≤ a.high.toNat*2^b.high.toNat :=
    Nat.mul_le_mul p.upper (Nat.pow_le_pow_right (by decide) q.upper)
  have below : a.low.toNat*2^b.low.toNat ≤ x.toNat*2^y.toNat :=
    Nat.mul_le_mul p.lower (Nat.pow_le_pow_right (by decide) q.lower)
  have value := Nat.lt_of_le_of_lt above high
  have low := Nat.lt_of_le_of_lt below value
  rw [IR.Bin.eval,masked mid]
  apply within <;> simp only [UInt64.le_iff_toNat_le,left _ _ lo low,left _ _ mid value,left _ _ ok high] <;> assumption

theorem quotient (p : Matches a x) (q : Matches b y) (pos : 0 < y) :
    Matches (interval (a.low/b.high) (a.high/max b.low 1)) (x/y) := by
  apply within <;> simp only [UInt64.le_iff_toNat_le,UInt64.toNat_div,max_nat,show (1 : UInt64).toNat = 1 from rfl]
  · exact divided p.lower q.upper pos
  · exact divided p.upper (Nat.max_le.mpr ⟨q.lower,pos⟩) (by omega)

theorem remainder (p : Matches a x) (q : Matches b y) (pos : 0 < y) :
    Matches (interval 0 (min a.high (b.high-1))) (x%y) := by
  refine within UInt64.zero_le ?_
  rw [UInt64.le_iff_toNat_le,min_nat,UInt64.toNat_mod,UInt64.toNat_sub,show (1 : UInt64).toNat = 1 from rfl]
  refine Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le ..) p.upper,?_⟩
  have hi := b.high.toNat_lt
  have ends : y.toNat ≤ b.high.toNat := q.upper
  have low := Nat.mod_lt x.toNat (show 0 < y.toNat from pos)
  omega

end Vive.Core.SSA.WordFacts
