-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Edges
import ViveProofs.Arithmetic.Floating.Binade

/-!
# Exact half-precision round trips and the binary64 midpoint witness

Widening to binary32 and raw narrowing recover every original
binary16 bit, including signaling NaN payloads. Canonical narrowing
recovers every ordinary value and maps NaNs to 0x7e00. In both
normal and subnormal cases the original significand is a grid
point, so nearest-even rounding is exact.

At 1 + 2⁻¹¹ + 2⁻⁵², direct binary64 narrowing rounds upward
to 0x3c01. A binary32 intermediate lands exactly on the midpoint
and would select the even predecessor, 0x3c00.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields Nearest roundBits roundBits_spec)

variable {p : Precision} {v : Fields}

private theorem recover_tiny (raw s : Bool) (f : Nat) (small : f < 1024) (pos : f ≠ 0) :
    target .binary32 raw (extend .raw ⟨s, 0, f⟩) = ⟨s, 0, f⟩ := by
  let k := f.log2
  have lo : k < 10 := tiny_index pos small
  have bound : 2^23 ≤ f * 2^(23-k) := (normalized pos small).1
  let t : Fields := ⟨s, 103+k, f * 2^(23-k)-2^23⟩
  have value : extend .raw ⟨s, 0, f⟩ = t := by simp only [extend, pos, ↓reduceIte]; rfl
  have low : t.exponent ≤ lastNormal .binary32 := by change 103+k ≤ 142; omega
  have count : places .binary32 t = 23-k := by
    change 13 + (113 - max 1 (103+k)) = 23-k
    omega
  have sig : Floating.significand .binary32 t = f*2^(23-k) := by
    change (if 103+k = 0 then 0 else 2^23) + (f * 2^(23-k)-2^23) = _
    rw [if_neg (by omega)]
    omega
  rw [value, target_finite raw low, rounded, count, sig, Floating.roundBits_exact f (by omega)]
  change (⟨s, (103+k-113) + f/1024, f%1024⟩ : Fields) = _
  simp only [Fields.mk.injEq, true_and]
  omega

private theorem recover_normal (raw s : Bool) (e f : Nat) (lo : e ≠ 0) (hi : e < 31) (small : f < 1024) :
    target .binary32 raw (extend .raw ⟨s, e, f⟩) = ⟨s, e, f⟩ := by
  let t : Fields := ⟨s, e + 112, f*2^13⟩
  have value : extend .raw ⟨s, e, f⟩ = t := by
    simp only [extend, lo, show e ≠ 31 by omega, ↓reduceIte]
    rfl
  have high : t.exponent ≤ lastNormal .binary32 := by change e+112 ≤ 142; omega
  have normal : firstNormal .binary32 ≤ t.exponent := by change 113 ≤ e+112; omega
  have count : places .binary32 t = 13 := normal_places normal
  have sig : Floating.significand .binary32 t = (1024+f)*2^13 := by
    change (if e+112 = 0 then 0 else 2^23) + f*2^13 = _
    rw [if_neg (by omega)]
    omega
  rw [value, target_finite raw high, rounded, count, sig, Floating.roundBits_exact _ (by decide)]
  change (⟨s, (e+112-113)+(1024+f)/1024, (1024+f)%1024⟩ : Fields) = _
  simp only [Fields.mk.injEq, true_and]
  omega

private theorem recover_fields (raw : Bool) (h : valid v) :
    target .binary32 raw (extend .raw v) =
      if raw = false ∧ v.exponent = 31 ∧ v.fraction ≠ 0 then Half.quietFields .binary16 else v := by
  obtain ⟨s, e, f⟩ := v
  change e ≤ 31 ∧ f < 1024 at h
  by_cases top : e = 31
  · subst e
    by_cases inf : f = 0
    · subst f
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      rfl
    have val : extend .raw ⟨s, 31, f⟩ = ⟨s, 255, f*2^13⟩ := by simp [extend, exceptional, inf]
    have isNaN : bad .binary32 ⟨s, 255, f*2^13⟩ := ⟨rfl, by change f*8192 ≠ 0; omega⟩
    rw [val, target_nan raw isNaN]
    have back : kept .binary32 (f*2^13) = f := by
      change max 1 (f*8192/8192) = f
      omega
    cases raw <;> simp only [inf, ne_eq, not_false_eq_true, and_true, Bool.true_eq_false,
      Bool.false_eq_true, nanFields, back, ↓reduceIte]
  simp only [top, false_and, and_false, ↓reduceIte]
  by_cases lo : e = 0
  · subst e
    by_cases z : f = 0
    · subst f
      have valid : Floating.Valid .binary32 ⟨s,0,0⟩ := ⟨Nat.zero_le _, Nat.two_pow_pos _⟩
      change target .binary32 raw ⟨s, 0, 0⟩ = zero s
      apply (zero_iff valid).mpr
      simp [Floating.magnitude]
    · exact recover_tiny raw s f h.2 z
  · exact recover_normal raw s e f lo (by omega) h.2

theorem narrow_wide (raw : Bool) (x : Raw) :
    narrow .binary32 raw (wide .raw x) = if raw = false ∧ nan x then quiet else x := by
  rw [narrow, wide_fields, recover_fields raw (Half.unpack_valid ..)]
  change Half.encode .binary16 (if raw = false ∧ nan x then _ else _) = _
  split
  · rfl
  · exact Half.encode_unpack ..

theorem raw_roundtrip (x : Raw) : narrow .binary32 true (wide .raw x) = x := by simp [narrow_wide]

theorem single_rounding :
    let x := BitVec.ofNat 64 0x3ff0020000000001
    (narrow .binary64 false x).toNat = 0x3c01 ∧
    (narrow .binary32 false (Vive.IEEE.convert .binary64 .binary32 x)).toNat = 0x3c00 := by
  let x := BitVec.ofNat 64 0x3ff0020000000001
  let m := 2^52 + 2^41 + 1
  have power : Vive.IEEE.logRatio m 1 = 52 := by
    apply (Floating.logRatio_iff (by decide) (by decide)).mpr
    unfold Floating.Binade Floating.Below
    decide
  have wide : Vive.IEEE.convert .binary64 .binary32 x = BitVec.ofNat 32 0x3f801000 := by
    have val : Vive.IEEE.decode .binary64 x = .finite false m (-52) := by
      rw [Floating.decode_eq, Floating.value, if_pos (by decide)]
      simp only [Vive.IEEE.Number.finite.injEq]
      decide
    rw [Vive.IEEE.convert, val]
    change Vive.IEEE.pack .binary32 false m 1 (-52) = _
    rw [Vive.IEEE.pack, power]
    decide
  change (narrow .binary64 false x).toNat = 0x3c01 ∧ _
  rw [wide]
  decide

end ViveProofs.Arithmetic.Binary16
