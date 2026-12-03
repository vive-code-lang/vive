-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Half.Encoding
import ViveProofs.Arithmetic.Floating.Observation

/-!
# VC-001 · Raw and canonical bfloat16 widening

Raw widening places the 16 input bits at the high end of the
binary32 encoding. The fields proof establishes the corresponding
bit shift and the exact numerical interpretation. Both signs of
zero and infinity are preserved, and a NaN retains its sign,
quiet bit and high fraction payload. Canonical widening chooses
the positive quiet NaN 0x7fc00000 for every NaN input.
-/

namespace ViveProofs.Arithmetic.BFloat16

open Floating (Fields)
open Vive.IEEE (Number)

abbrev Raw := Half.Raw
abbrev Single := Vive.IEEE.Raw .binary32
abbrev fields := Half.unpack .bfloat16
abbrev decoded := Half.decode .bfloat16
abbrev valid := Half.Valid .bfloat16
abbrev nan := Half.nan .bfloat16
abbrev quiet := Half.quiet .bfloat16

/-- Keep the sign and exponent, placing the seven stored fraction
    bits at the top of the 23-bit binary32 fraction. -/
def extend (v : Fields) : Fields := {v with fraction := v.fraction * 2^16}

def widen (x : Raw) : Single := Floating.encode .binary32 (extend (fields x))

def widenCanonical (x : Raw) := if nan x then Vive.IEEE.quietNaN .binary32 else widen x

theorem extend_valid (v : Fields) (h : valid v) : Floating.Valid .binary32 (extend v) := by
  change v.exponent ≤ 255 ∧ v.fraction < 128 at h
  change v.exponent ≤ 255 ∧ v.fraction * 65536 < 8388608
  omega

theorem widen_fields (x : Raw) : Floating.unpack .binary32 (widen x) = extend (fields x) :=
  Floating.unpack_encode (extend_valid _ (Half.unpack_valid ..))

theorem widen_pattern (x : Raw) : (widen x).toNat = x.toNat * 2^16 := by
  have expand (v : Fields) : Floating.encoding .binary32 (extend v) = Half.encoding .bfloat16 v * 2^16 := by
    change (if v.negative then 2^31 else 0) + v.exponent * 2^23 + v.fraction * 2^16 =
      ((if v.negative then 2^15 else 0) + v.exponent * 2^7 + v.fraction) * 2^16
    split <;> omega
  rw [widen, Floating.encoded_nat (extend_valid _ (Half.unpack_valid ..)), expand, Half.encoded_bits]

/-- The exact finite value gains sixteen low zero significand bits
    and reduces its binary scale by sixteen. NaN fractions gain the
    same low zeros while retaining the original sign and quiet bit. -/
def expanded : Number → Number
  | .finite sign m s => .finite sign (m*2^16) (s-16)
  | .infinity sign => .infinity sign
  | .nan sign q f => .nan sign q (f*2^16)

private theorem significand_extended (v : Fields) :
    Floating.significand .binary32 (extend v) = Half.significand .bfloat16 v * 2^16 := by
  change (if v.exponent = 0 then 0 else 2^23) + v.fraction * 2^16 =
    ((if v.exponent = 0 then 0 else 2^7) + v.fraction) * 2^16
  split <;> omega

private theorem scale_extended (v : Fields) :
    Floating.scale .binary32 (extend v) = Half.scale .bfloat16 v - 16 := by
  change (↑(max 1 v.exponent) : Int) - 127 - 23 = (↑(max 1 v.exponent) : Int) - 127 - 7 - 16
  omega

private theorem expand_value (v : Fields) : Floating.value .binary32 (extend v) = expanded (Half.value .bfloat16 v) := by
  unfold Floating.value Half.value
  have exponent : (extend v).exponent = v.exponent := rfl
  have zero : (extend v).fraction = 0 ↔ v.fraction = 0 := by unfold extend; dsimp; omega
  have quietBit : Vive.IEEE.Precision.binary32.unit / 2 ≤ (extend v).fraction ↔ Half.Format.bfloat16.unit / 2 ≤ v.fraction := by
    change 2^22 ≤ v.fraction * 2^16 ↔ 64 ≤ v.fraction
    omega
  simp only [exponent, show Vive.IEEE.Precision.binary32.special = Half.Format.bfloat16.special from rfl,
    zero, quietBit, significand_extended, scale_extended]
  split <;> first | rfl | split <;> rfl

theorem widen_exact (x : Raw) : Vive.IEEE.decode .binary32 (widen x) = expanded (decoded x) := by
  rw [Floating.decode_eq, widen_fields, expand_value]
  rfl

theorem widen_nan (x : Raw) : Floating.IsNaN .binary32 (widen x) ↔ nan x := by
  unfold Floating.IsNaN
  rw [widen_fields]
  change ((fields x).exponent = 255 ∧ (fields x).fraction*65536 ≠ 0) ↔
    ((fields x).exponent = 255 ∧ (fields x).fraction ≠ 0)
  omega

theorem canonical_bits (x : Raw) :
    (widenCanonical x).toNat = if nan x then 0x7fc00000 else x.toNat * 2^16 := by
  unfold widenCanonical
  split <;> first | rfl | exact widen_pattern x

end ViveProofs.Arithmetic.BFloat16
