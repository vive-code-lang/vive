-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Half.Encoding
import Vive.Compiler.Correspondence.Conversion.Binary16

/-!
# VC-001 · Exact numerical widening of every binary16 encoding

A positive binary16 significand is normalized by moving its leading
one to bit 23. The binary32 scale decreases by the same shift, so
the two finite values agree exactly. Zero retains its sign. Infinities
retain their signs and the three NaN policies are specified at the
level of sign, quiet bit and payload, including signaling inputs.
-/

namespace ViveProofs.Arithmetic.Binary16

open Floating (Fields)
open Vive.IEEE (Number)

abbrev Raw := Half.Raw
abbrev Single := Vive.IEEE.Raw .binary32
abbrev fields := Half.unpack .binary16
abbrev decoded := Half.decode .binary16
abbrev valid := Half.Valid .binary16
abbrev nan := Half.nan .binary16
abbrev quiet := Half.quiet .binary16

abbrev Policy := Vive.Compiler.Correspondence.Conversion.Binary16.Policy

/-- Increase in significand width when moving a finite value onto
    the binary32 grid. Signed zero uses the two minimum scales. -/
def growth (m : Nat) := if m = 0 then 125 else 23 - m.log2

theorem tiny_index (pos : f ≠ 0) (small : f < 1024) : Nat.log2 f < 10 :=
  (Nat.log2_lt pos).mpr small

theorem normalized (pos : f ≠ 0) (small : f < 1024) :
    2^23 ≤ f * 2^(23 - f.log2) ∧ f * 2^(23 - f.log2) < 2^24 := by
  have k := tiny_index pos small
  have low := Nat.mul_le_mul_right (2^(23 - f.log2)) (Nat.log2_self_le pos)
  have high := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := f)) (Nat.two_pow_pos (23 - f.log2))
  rw [← Nat.pow_add, show f.log2 + (23-f.log2) = 23 by omega] at low
  rw [← Nat.pow_add, show f.log2 + 1 + (23-f.log2) = 24 by omega] at high
  exact ⟨low, high⟩

theorem growth_normal (small : f < 1024) : growth (1024+f) = 13 := by
  have pos : 1024+f ≠ 0 := by omega
  have lo := Nat.log2_lt (k := 10) pos
  have hi := Nat.log2_lt (k := 11) pos
  rw [growth, if_neg pos]
  omega

def quietPayload (f : Nat) := (512 + f % 512) * 2^13

def exceptional (mode : Policy) (v : Fields) : Fields :=
  if v.fraction = 0 then ⟨v.negative, 255, 0⟩
  else match mode with
  | .raw => ⟨v.negative, 255, v.fraction * 2^13⟩
  | .quiet => ⟨v.negative, 255, quietPayload v.fraction⟩
  | .canonical => ⟨false, 255, 2^22⟩

def extend (mode : Policy) (v : Fields) : Fields :=
  if v.exponent = 0 then
    if v.fraction = 0 then ⟨v.negative, 0, 0⟩
    else ⟨v.negative, 103 + v.fraction.log2, v.fraction * 2^(23 - v.fraction.log2) - 2^23⟩
  else if v.exponent = 31 then exceptional mode v
  else ⟨v.negative, v.exponent + 112, v.fraction * 2^13⟩

def wide (mode : Policy) (x : Raw) : Single := Floating.encode .binary32 (extend mode (fields x))

theorem extend_valid (mode : Policy) (v : Fields) (h : valid v) : Floating.Valid .binary32 (extend mode v) := by
  change v.exponent ≤ 31 ∧ v.fraction < 1024 at h
  change (extend mode v).exponent ≤ 255 ∧ (extend mode v).fraction < 2^23
  unfold extend
  split
  · split
    · simp
    · rename_i nonzero
      have k := tiny_index nonzero h.2
      have bound := normalized nonzero h.2
      dsimp
      omega
  · split
    · unfold exceptional
      split
      · simp
      · cases mode <;> simp [quietPayload] <;> omega
    · dsimp
      omega

theorem wide_fields (mode : Policy) (x : Raw) : Floating.unpack .binary32 (wide mode x) = extend mode (fields x) :=
  Floating.unpack_encode (extend_valid _ _ (Half.unpack_valid ..))

theorem wide_bits (mode : Policy) (x : Raw) : (wide mode x).toNat = Floating.encoding .binary32 (extend mode (fields x)) :=
  Floating.encoded_nat (extend_valid _ _ (Half.unpack_valid ..))

def expanded (mode : Policy) : Number → Number
  | .finite sign m s => .finite sign (m * 2^growth m) (s - growth m)
  | .infinity sign => .infinity sign
  | .nan sign q f => match mode with
    | .raw => .nan sign q (f * 2^13)
    | .quiet => .nan sign true (quietPayload f)
    | .canonical => .nan false true (2^22)

private theorem exceptional_value (mode : Policy) (sign : Bool) (f : Nat) :
    Floating.value .binary32 (exceptional mode ⟨sign, 31, f⟩) =
      expanded mode (Half.value .binary16 ⟨sign, 31, f⟩) := by
  by_cases zero : f = 0
  · subst f
    rfl
  simp only [exceptional, zero, ↓reduceIte]
  have signal : 2^22 ≤ f * 2^13 ↔ 512 ≤ f := by omega
  have quietHigh : 2^22 ≤ quietPayload f := by unfold quietPayload; omega
  have nonzero : f * 2^13 ≠ 0 := by omega
  have nz : quietPayload f ≠ 0 := by omega
  cases mode <;>
    simp only [Half.value, Floating.value, expanded,
      show Half.Format.binary16.special = 31 from rfl,
      show Vive.IEEE.Precision.binary32.special = 255 from rfl,
      show Half.Format.binary16.unit / 2 = 512 from rfl,
      show Vive.IEEE.Precision.binary32.unit / 2 = 2^22 from rfl,
      Nat.lt_irrefl, zero, nonzero, nz, signal, quietHigh, ↓reduceIte] <;> rfl

theorem extend_value (mode : Policy) (v : Fields) (h : valid v) :
    Floating.value .binary32 (extend mode v) = expanded mode (Half.value .binary16 v) := by
  obtain ⟨s,e,f⟩ := v
  change e ≤ 31 ∧ f < 1024 at h
  by_cases spec : e = 31
  · subst e
    exact exceptional_value mode s f
  have finite : e < Half.Format.binary16.special := by change e < 31; omega
  rw [Half.value, if_pos finite]
  by_cases low : e = 0
  · subst e
    by_cases zero : f = 0
    · subst f
      change Number.finite s 0 (-149) = Number.finite s (0 * 2^125) (-149)
      rw [Nat.zero_mul]
    have k := tiny_index zero h.2
    have norm := normalized zero h.2
    have bound : 103 + f.log2 < Vive.IEEE.Precision.binary32.special := by change _ < 255; omega
    simp only [extend, zero, ↓reduceIte, Floating.value, bound]
    simp only [Floating.significand, Half.significand, expanded, show 103 + f.log2 ≠ 0 by omega,
      growth, Nat.zero_add, zero, ↓reduceIte]
    change Number.finite s (2^23 + (f * 2^(23 - f.log2) - 2^23))
      ((↑(max 1 (103 + f.log2)) : Int) - 127 - 23) = .finite s (f * 2^(23 - f.log2)) (-24 - (↑(23 - f.log2) : Int))
    simp only [Number.finite.injEq, true_and]
    omega
  have bound : e + 112 < Vive.IEEE.Precision.binary32.special := by change _ < 255; omega
  simp only [extend, low, spec, ↓reduceIte, Floating.value, bound]
  simp only [Floating.significand, Half.significand, expanded, show e + 112 ≠ 0 by omega, low, ↓reduceIte,
    show Half.Format.binary16.unit = 1024 from rfl, growth_normal h.2]
  change Number.finite s (2^23 + f*2^13) ((↑(max 1 (e+112)) : Int)-127-23) =
    .finite s ((1024+f)*2^13) ((↑(max 1 e) : Int)-15-10-13)
  simp only [Number.finite.injEq, true_and]
  omega

/-- The decoded result has exactly the specified significand and
    scale for finite inputs and the selected NaN sign and payload. -/
theorem wide_exact (mode : Policy) (x : Raw) :
    Vive.IEEE.decode .binary32 (wide mode x) = expanded mode (decoded x) := by
  rw [Floating.decode_eq, wide_fields, extend_value mode _ (Half.unpack_valid ..)]
  rfl

end ViveProofs.Arithmetic.Binary16
