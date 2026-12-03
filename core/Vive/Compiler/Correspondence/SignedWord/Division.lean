-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord.Representation

/-! The emitted signed division uses unsigned magnitudes and restores
    the sign after divmod. Its quotient rounds toward zero. The
    remainder has the dividend's sign and always fits the carrier. -/
namespace Vive.Compiler.Correspondence.SignedWord
def orient (w mask : UInt64) := (w ^^^ mask) - mask

@[simp] theorem orient_zero (x : UInt64) : orient x 0 = x := by simp [orient]

@[simp] theorem orient_neg (x : UInt64) : orient x (-1) = -x := by
  simp [orient, UInt64.sub_eq_add_neg, ←UInt64.neg_eq_not_add]

def magnitude (x : UInt64) := orient x (extension x)

theorem magnitude_value (x : UInt64) : (magnitude x).toNat = (integer x).natAbs := by
  have size := x.toNat_lt
  rw [magnitude,extension_eq,integer_eq]
  split <;> split <;> simp only [orient_neg,orient_zero,UInt64.toNat_neg,UInt64.size] <;> omega

theorem magnitude_zero (y : UInt64) : magnitude y = 0 ↔ integer y = 0 := by
  rw [←UInt64.toNat_inj,magnitude_value]
  simp

def mixed (a b : Int) := decide (a < 0) != decide (b < 0)

def signOfQuotient (x y : UInt64) := extension x ^^^ extension y

theorem signs (x y : UInt64) :
    signOfQuotient x y = if mixed (integer x) (integer y) then -1 else 0 := by
  unfold signOfQuotient
  simp only [extension_eq]
  by_cases a : integer x < 0 <;> by_cases b : integer y < 0 <;> simp [mixed,a,b]

private theorem divided (x y : Int) : x.tdiv y =
    if mixed x y then -((x.natAbs / y.natAbs : Nat) : Int) else (x.natAbs / y.natAbs : Nat) := by
  cases x <;> cases y <;> simp [Int.tdiv,mixed]; split <;> omega

private theorem remainder (x y : Int) : x.tmod y =
    if x < 0 then -((x.natAbs % y.natAbs : Nat) : Int) else (x.natAbs % y.natAbs : Nat) := by
  cases x <;> cases y <;> simp [Int.tmod] <;> split <;> omega

def absQuotient (x y : UInt64) := magnitude x / magnitude y

def absRemainder (x y : UInt64) := magnitude x % magnitude y

theorem quotient_unsigned (x y : UInt64) :
    (absQuotient x y).toNat = (integer x).natAbs / (integer y).natAbs := by
  simp [absQuotient,magnitude_value]

theorem remainder_unsigned (x y : UInt64) :
    (absRemainder x y).toNat = (integer x).natAbs % (integer y).natAbs := by
  simp [absRemainder,magnitude_value]

def quotientBound (x y : UInt64) := signOfQuotient x y ||| (sign-1)

theorem quotient_fits (x y : UInt64) :
    absQuotient x y ≤ quotientBound x y ↔ fits ((integer x).tdiv (integer y)) := by
  have hx := fits_integer x
  have h := Nat.div_le_self (integer x).natAbs (integer y).natAbs
  rw [UInt64.le_iff_toNat_le,quotient_unsigned,divided,quotientBound,signs]
  generalize (integer x).natAbs / (integer y).natAbs = q at *
  unfold fits at *
  split
  · change _ ≤ 2^64-1 ↔ _
    omega
  · change _ ≤ 2^63-1 ↔ _
    omega

theorem quotient_exception (x y : UInt64) :
    ¬fits ((integer x).tdiv (integer y)) ↔ integer x = -(2^63) ∧ integer y = -1 := by
  have hx := fits_integer x
  have bound := Int.natAbs_tdiv_le_natAbs (integer x) (integer y)
  by_cases neg : integer x = -(2^63)
  · by_cases a : integer y = -1
    · simp [neg,a,fits]
    by_cases b : integer y = 0
    · simp [neg,b,fits]
    by_cases c : integer y = 1
    · simp [neg,c,fits]
    have many : 1 < (integer y).natAbs := by omega
    have smaller : ((integer x).tdiv (integer y)).natAbs < (integer x).natAbs := by
      rw [Int.natAbs_tdiv]
      apply Nat.div_lt_self (by omega) many
    unfold fits at *; omega
  · unfold fits at *; omega

theorem remainder_fits (x y : UInt64) : fits ((integer x).tmod (integer y)) := by
  have hx := fits_integer x
  have h := Nat.mod_le (integer x).natAbs (integer y).natAbs
  unfold fits at *
  rw [remainder]
  split <;> omega

theorem quotient_value (x y : UInt64) :
    orient (absQuotient x y) (signOfQuotient x y) = encode ((integer x).tdiv (integer y)) := by
  rw [signs,divided,←quotient_unsigned]
  split <;> simp [encode_neg]

theorem remainder_value (x y : UInt64) :
    orient (absRemainder x y) (extension x) = encode ((integer x).tmod (integer y)) := by
  rw [extension_eq,remainder,←remainder_unsigned]
  split <;> simp [encode_neg]

end Vive.Compiler.Correspondence.SignedWord
