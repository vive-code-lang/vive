-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE

/-!
# VC-007 · Encoding a floating-point value

The fraction occupies the low bits. The exponent follows, and the sign
occupies the high bit. Exponent zero omits the leading significand bit.
An all-ones exponent selects infinity for a zero fraction and a NaN
otherwise. The highest bit of a NaN fraction distinguishes a quiet NaN.

The two field conversions are inverse at both supported precisions. The
reference decoder agrees with the interpretation of these fields.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

structure Fields where
  negative : Bool
  exponent : Nat
  fraction : Nat
  deriving DecidableEq, Repr

def Valid (p : Precision) (v : Fields) : Prop :=
  v.exponent ≤ p.special ∧ v.fraction < p.unit

def signWeight (p : Precision) : Nat := 2 ^ (p.width - 1)

def encoding (p : Precision) (v : Fields) : Nat :=
  (if v.negative then signWeight p else 0) + v.exponent * p.unit + v.fraction

def encode (p : Precision) (v : Fields) : Raw p := BitVec.ofNat p.width (encoding p v)

def unpack (p : Precision) (raw : Raw p) : Fields :=
  { negative := raw.toNat / signWeight p == 1
    exponent := raw.toNat / p.unit % (p.special + 1)
    fraction := raw.toNat % p.unit }

def significand (p : Precision) (v : Fields) :=
  (if v.exponent = 0 then 0 else p.unit) + v.fraction

def scale (p : Precision) (v : Fields) :=
  Int.ofNat (max 1 v.exponent) - p.bias - p.fractionBits

/-- The value of a finite field tuple is the signed significand times
    two to the power given by its scale. -/
def value (p : Precision) (v : Fields) : Number :=
  if v.exponent < p.special then .finite v.negative (significand p v) (scale p v)
  else if v.fraction = 0 then .infinity v.negative
  else .nan v.negative (decide (p.unit / 2 ≤ v.fraction)) v.fraction

theorem unpack_valid (p : Precision) (raw : Raw p) : Valid p (unpack p raw) := by
  unfold Valid unpack
  have field := Nat.mod_lt (raw.toNat / p.unit) (Nat.zero_lt_succ p.special)
  exact ⟨Nat.le_of_lt_succ field, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem encoding_lt (valid : Valid p v) : encoding p v < 2 ^ p.width := by
  obtain ⟨negative, e, f⟩ := v
  cases p <;> cases negative <;>
    simp [encoding, signWeight, Valid, Precision.special, Precision.unit, Precision.width,
      Precision.exponentBits, Precision.fractionBits] at valid ⊢ <;> omega

theorem encoded_nat (valid : Valid p v) : (encode p v).toNat = encoding p v := by
  rw [encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (encoding_lt valid)]

theorem unpack_encode (valid : Valid p v) : unpack p (encode p v) = v := by
  simp only [unpack, encoded_nat valid]
  obtain ⟨negative, e, f⟩ := v
  cases p <;> cases negative <;>
    simp [encoding, signWeight, Valid, Precision.special, Precision.unit, Precision.width,
      Precision.exponentBits, Precision.fractionBits] at valid ⊢ <;> omega

theorem encode_unpack (p : Precision) (raw : Raw p) : encode p (unpack p raw) = raw := by
  apply BitVec.eq_of_toNat_eq
  rw [encoded_nat (unpack_valid p raw)]
  have bound := raw.isLt
  cases p <;>
    simp [encoding, unpack, signWeight, Precision.special, Precision.unit, Precision.width,
      Precision.exponentBits, Precision.fractionBits] at bound ⊢ <;> split <;> omega

theorem unit_pos (p : Precision) : 0 < p.unit := Nat.two_pow_pos _
theorem special_pos (p : Precision) : 0 < p.special := by cases p <;> decide

private theorem negative_eq (p : Precision) (raw : Raw p) :
    decide (2 ^ (p.width - 1) ≤ raw.toNat) = (unpack p raw).negative := by
  apply Bool.eq_iff_iff.mpr
  have bound := raw.isLt
  cases p <;>
    simp [unpack, signWeight, Precision.width, Precision.exponentBits, Precision.fractionBits] at bound ⊢ <;>
    omega

theorem decode_eq (p : Precision) (raw : Raw p) : decode p raw = value p (unpack p raw) := by
  let v := unpack p raw
  have h := (unpack_valid p raw).1
  change v.exponent ≤ p.special at h
  have exps : 2 ^ p.exponentBits = p.special + 1 := by cases p <;> decide
  simp only [Vive.IEEE.decode, negative_eq, exps, beq_iff_eq]
  change (if v.exponent = p.special then
    if v.fraction = 0 then .infinity v.negative
    else .nan v.negative (decide (p.unit / 2 ≤ v.fraction)) v.fraction
    else if v.exponent = 0 then .finite v.negative v.fraction (1 - p.bias - p.fractionBits)
    else .finite v.negative (p.unit + v.fraction) ((v.exponent : Int) - p.bias - p.fractionBits)) = value p v
  by_cases special : v.exponent = p.special
  · simp [value, special]
  · have regular : v.exponent < p.special := Nat.lt_of_le_of_ne h special
    simp only [value, special, regular, ↓reduceIte, significand, scale]
    by_cases subnormal : v.exponent = 0
    · simp [subnormal]
    · simp [subnormal, Nat.max_eq_right (Nat.pos_of_ne_zero subnormal)]

theorem decode_encode (valid : Valid p v) : decode p (encode p v) = value p v := by
  rw [decode_eq, unpack_encode valid]

theorem decode_iff (p : Precision) (raw : Raw p) (n : Number) :
    decode p raw = n ↔ ∃ v, Valid p v ∧ encode p v = raw ∧ value p v = n := by
  constructor
  · intro h
    exact ⟨unpack p raw, unpack_valid p raw, encode_unpack p raw, (decode_eq p raw).symm.trans h⟩
  · rintro ⟨v, valid, rfl, rfl⟩
    exact decode_encode valid

theorem decode_zero (p : Precision) (s : Bool) :
    decode p (zero p s) = .finite s 0 (1 - p.bias - p.fractionBits) := by
  cases p <;> cases s <;> rfl

theorem decode_infinity (p : Precision) (s : Bool) :
    decode p (infinity p s) = .infinity s := by
  cases p <;> cases s <;> rfl

theorem decode_canonical (p : Precision) :
    decode p (quietNaN p) = .nan false true (p.unit / 2) := by
  cases p <;> rfl

private theorem value_inj (vx : Valid p x) (vy : Valid p y) (eq : value p x = value p y) :
    x = y := by
  obtain ⟨s, e, f⟩ := x
  obtain ⟨t, d, g⟩ := y
  unfold Valid at vx vy
  dsimp only at vx vy
  by_cases left : e < p.special <;> by_cases right : d < p.special
  all_goals simp only [value, left, right, ↓reduceIte] at eq
  · simp only [Number.finite.injEq, significand, scale] at eq
    obtain ⟨rfl, mantissa, expo⟩ := eq
    change (↑(max 1 e) : Int) - p.bias - p.fractionBits = (↑(max 1 d) : Int) - p.bias - p.fractionBits at expo
    simp only [Fields.mk.injEq, true_and]
    split at mantissa <;> split at mantissa <;> omega
  · split at eq <;> contradiction
  · split at eq <;> contradiction
  · have same : e = d := by omega
    subst d
    by_cases f = 0 <;> by_cases g = 0 <;> simp_all

/-- Core's decoded number retains the sign and payload, so its fields
    uniquely determine the original bit pattern. -/
theorem decode_inj (h : decode p a = decode p b) : a = b := by
  simp only [decode_eq] at h
  have same := value_inj (unpack_valid p a) (unpack_valid p b) h
  rw [← encode_unpack p a, same, encode_unpack]

theorem zero_of_decoded (h : decode p a = .finite s 0 e) : a = zero p s := by
  rw [decode_eq] at h
  let v := unpack p a
  change value p v = _ at h
  have small := unit_pos p
  unfold value at h
  split at h
  · obtain ⟨same, zero, exp⟩ := Number.finite.inj h
    unfold significand at zero
    have ex : v.exponent = 0 := by split at zero <;> omega
    have frac : v.fraction = 0 := by rw [ex] at zero; simpa using zero
    rw [← encode_unpack p a]
    change encode p v = _
    simp only [encode, encoding, same, ex, frac]
    rfl
  · split at h <;> contradiction

end ViveProofs.Arithmetic.Floating
